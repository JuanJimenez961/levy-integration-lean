"""Optional full proof export. Run from the built project with lake env python3."""
import collections
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
HELPERS = {"LevyIntegration.Noise.upper._unsafe_rec", "LevyIntegration.pastGrid._unsafe_rec"}


def inventory():
    result = subprocess.check_output(
        ["lean", "-DwarningAsError=true", HERE / "Inventory.lean"], text=True
    )
    modules, helpers, roots = set(), set(), {}
    for row in result.splitlines():
        if row.startswith("MODULE "):
            modules.add(row.split()[1])
            continue
        kind, _, name = row.split()
        if kind == "HELPER":
            helpers.add(name)
        elif kind in {"THEOREM", "OTHER"} and roots.setdefault(name, kind) == kind:
            continue
        else:
            raise ValueError(row)
    sources = {"LevyIntegration"} | {
        ".".join(p.with_suffix("").parts) for p in Path("LevyIntegration").rglob("*.lean")
    }
    if not roots or helpers != HELPERS or sources != modules:
        raise ValueError((helpers, sources ^ modules))
    print(len(modules), "modules,", len(roots), "roots. Excluding", sorted(helpers), flush=True)
    return roots


def coverage(proof, roots):
    expected = {
        tuple(int(p) if p.isdecimal() else p for p in name.split(".")): kind
        for name, kind in roots.items()
    }
    names, found, axioms = {0: ()}, set(), set()
    with proof.open("rb") as stream:
        for row in stream:
            if not row.startswith((b'{"in":', b'{"axiom":', b'{"thm":', b'{"def":',
                                   b'{"opaque":', b'{"inductive":')):
                continue
            item = json.loads(row)
            if "in" in item:
                part = item.get("str", item.get("num"))
                if item["in"] in names:
                    raise ValueError("Repeated name index")
                names[item["in"]] = names[part["pre"]] + (part.get("str", part.get("i")),)
                continue
            kind = next(iter(item))
            entries = ([e for group in item[kind].values() for e in group]
                       if kind == "inductive" else [item[kind]])
            for entry in entries:
                name = names[entry["name"]]
                if kind == "axiom":
                    axioms.add(".".join(map(str, name)))
                if name in expected:
                    if (kind == "thm") != (expected[name] == "THEOREM"):
                        raise ValueError(name)
                    found.add(name)
    if axioms - ALLOWED or expected.keys() - found:
        raise ValueError((axioms - ALLOWED, expected.keys() - found))
    print("Covered", collections.Counter(expected[n] for n in found), sorted(axioms), flush=True)


def main():
    bindir = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    roots = inventory()
    with tempfile.TemporaryDirectory(prefix="levy-export-") as tmp:
        proof = Path(tmp) / "proof.jsonl"
        with proof.open("wb") as out:
            subprocess.run([bindir / "leanexport", "LevyIntegration", "--", *sorted(roots)],
                           stdout=out, check=True)
        coverage(proof, roots)
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps(dict(
            use_stdin=False, export_file_path=str(proof), permitted_axioms=sorted(ALLOWED),
            unpermitted_axiom_hard_error=True, num_threads=3, nat_extension=True, string_extension=True
        )))
        for checker, args in [("con-ron", [proof]), ("nanoda_bin", [config]),
                              ("leanchecker", ["--from-export", proof]),
                              ("leanchecker-paranoid", ["--from-export", proof])]:
            print("Running", checker, flush=True)
            subprocess.run([bindir / checker, *args], check=True)
            print("Passed", checker, flush=True)


if __name__ == "__main__":
    main()
