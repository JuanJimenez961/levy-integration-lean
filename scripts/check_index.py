"""Verify the guide examples and check or regenerate the source index after building LevyIntegration."""

import argparse
from collections import Counter, defaultdict
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path("LevyIntegration")
INDEX = Path("docs/index")
GROUPS = [
    ("foundations", "Pure jumps, drift, the Daniell criterion and deterministic laws",
     ("Algebra", "Law")),
    ("processes", "Integral processes, stopping and marked jumps", ("Process", "Marked")),
    ("variance", "Finite-variance white and colored jump noise", ("Variance",)),
    ("sources", "Poisson and Gaussian sources and the common filtration",
     ("Poisson", "Source", "Projection", "Future")),
    ("gaussian", "Gaussian white noise and spatial coloring", ("Gaussian", "Color")),
    ("mixed", "Mixed bases, separate integrands and maximal estimates",
     ("Mixed", "Pair", "Estimates")),
    ("rules", "Daniell means, regularity and stochastic calculus for simple rules",
     ("Rules", "Regularity", "DaniellCalculus")),
    ("ito", "Multivariate Itô formulas, quadratic covariation and characteristics",
     ("Ito", "Calculus", "Quadratic", "Characteristics")),
    ("exponential", "Doléans–Dade exponentials and integral equations",
     ("DoleansDade", "StochasticExponential")),
    ("kernels", "Predictable coefficients, inhomogeneous bases and measurable triplets",
     ("Kernel", "Inhomogeneous", "Randomization")),
    ("spatial", "Spatial control measures, intrinsic integration and calculus",
     ("Spatial", "SpatialDaniell", "SpatialCalculus")),
    ("fubini", "Stochastic Fubini and parameterized integrals", ("Fubini", "KernelFubini")),
]
BY_PREFIX = {prefix: group for group, _, names in GROUPS for prefix in names}
DECL = re.compile(
    r"^(?:(?:@\[[^\]]+\]|noncomputable|protected|private|public|unsafe|scoped|partial|local) +)*"
    r"(theorem|lemma|def|inductive|class|structure|instance|abbrev|alias|axiom|example)\s+(\S+)"
)
HEADER = re.compile(r"^## \[([^\]]+)\]\([^)]+\)\n\n([^\n]+)", re.M)
CATEGORIES = ["Results", "Definitions and types", "Instances", "Private proofs",
              "Private definitions", "Private instances"]


def lean_ranges():
    """Use elaborated names, visibility and line numbers, including private lemmas."""
    output = subprocess.check_output(
        ["lean", "-DwarningAsError=true", "scripts/Declarations.lean"], text=True
    )
    rows = defaultdict(list)
    for line in output.splitlines():
        if not line.startswith("LevyIntegration."):
            continue
        module, _, number, name, kind, vis = line.split("\t")
        rows[module, int(number)].append((name, kind, vis))
    if not rows:
        raise ValueError("Lean returned no declaration ranges")
    return rows


def category(kind, private):
    if kind in {"theorem", "lemma"}:
        return "Private proofs" if private else "Results"
    if kind == "instance":
        return "Private instances" if private else "Instances"
    return "Private definitions" if private else "Definitions and types"


def source_entries(path, rows):
    """Skip generated names sharing a line with the original declaration."""
    module = ".".join(path.with_suffix("").parts)
    source = path.read_text(encoding="utf-8")
    # Preserve line numbers while ignoring comments in declaration position.
    code = re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), source, flags=re.S)
    groups = defaultdict(list)
    for number, line in enumerate(code.splitlines(), 1):
        match = DECL.match(line)
        if not match:
            continue
        kind, suffix = match.groups()
        found = [(n, k, v) for n, k, v in rows[module, number]
                 if kind == "instance" or n == suffix or n.endswith("." + suffix)]
        if len(found) != 1:
            raise ValueError((path, number, line, found))
        name, role, access = found[0]
        if kind in {"theorem", "lemma"} and role != "thm":
            raise ValueError((name, role))
        label = name.removeprefix("LevyIntegration.")
        groups[category(kind, access == "private")].append(
            f"[`{label}`](../../{path.as_posix()}#L{number})"
        )
    return groups


def title(path):
    heading = re.search(r"/-!\s*#\s*(.*?)(?: -/|\n)", path.read_text(encoding="utf-8"))
    if heading:
        return heading[1].strip().rstrip(".") + "."
    return "Collects the imports for this topic."


def render(rows, annotations):
    pages = defaultdict(list)
    totals = Counter()
    for path in sorted(ROOT.rglob("*.lean")):
        short = ".".join(path.with_suffix("").parts[1:])
        prefix = short.split(".")[0]
        if "." in short and prefix not in BY_PREFIX:
            raise ValueError(f"Choose an index group for {prefix}")
        group = BY_PREFIX.get(prefix, "foundations")
        entries = source_entries(path, rows)
        if not entries:
            totals["Import modules"] += 1
        totals["Source modules"] += 1
        pages[group].append(f"## [{short}](../../{path.as_posix()})\n")
        pages[group].append(annotations.get(short, title(path)) + "\n")
        for label in CATEGORIES:
            if entries[label]:
                totals[label] += len(entries[label])
                pages[group].append(f"- **{label}** · " + " · ".join(entries[label]))
        if entries:
            pages[group].append("")
    for group, heading, _ in GROUPS:
        front = [f"# {heading}", "", "[All topics](../../README.md#complete-declaration-index)",
                 "", "Names omit the leading `LevyIntegration.` namespace. "
                 "Links open the declaration in its source file.", ""]
        yield INDEX / f"{group}.md", "\n".join(front + pages[group]).rstrip() + "\n"
    print(f"{totals['Source modules'] + 1} modules including the root, "
          f"{totals['Import modules'] + 1} import modules")
    for label in CATEGORIES:
        print(label, totals[label])


def check_examples():
    """Compile every fenced Lean example in its own file, with only its stated imports."""
    guides = [Path("README.md"), *sorted(Path("docs").rglob("*.md"))]
    count = 0
    with tempfile.TemporaryDirectory(prefix="levy-examples-") as tmp:
        for guide in guides:
            text = guide.read_text(encoding="utf-8")
            for block in re.finditer(r"^```lean\n(.*?)^```$", text, re.M | re.S):
                count += 1
                line = text.count("\n", 0, block.start()) + 2
                print(f"Checking {guide} at line {line}", flush=True)
                path = Path(tmp) / f"Example{count}.lean"
                path.write_text(block[1], encoding="utf-8")
                subprocess.run(["lean", "-DwarningAsError=true", path], check=True)
    if not count:
        raise ValueError("No Lean examples found")
    print("Checked", count, "examples")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate links and retain summaries")
    args = parser.parse_args()
    if args.write:
        INDEX.mkdir(exist_ok=True, parents=True)
    # Summaries can be edited by hand. The link lists come from Lean and the source.
    annotations = {}
    for path in INDEX.glob("*.md"):
        annotations.update(HEADER.findall(path.read_text(encoding="utf-8")))
    stale = []
    for path, page in render(lean_ranges(), annotations):
        if args.write:
            path.write_text(page, encoding="utf-8")
        elif not path.exists() or path.read_text(encoding="utf-8") != page:
            stale.append(path.name)
    if stale:
        raise SystemExit("Stale declaration index in " + ", ".join(stale))
    check_examples()


if __name__ == "__main__":
    main()
