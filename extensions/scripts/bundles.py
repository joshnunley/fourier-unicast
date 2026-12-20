"""Assemble optional batches without changing the local declarations."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]

BASE = """Cycles Protocol Machine Delivery Circuit Stages
Placement Transform Links Balls Routing Capacity Comparison Coordinates
Integral Clear Scaled Groups Enlarge Overlay Abelian Layer Universal Digits
Fourier Radices Sizing Reduction Recipe Schedule Cluster Cubic Simulation
Regular Growth Rate Exponent Exchange Separate Sessions Partners Programs Main""".split()
SHAPE = """Cover Degree Spin SeparatePorts Ports Odd Relabel Fit Exact
Disjoint AllSizes Book Unify Complete""".split()
CAUSAL = """ShuffleMoment DemandMix Spread FamilyEntropy LightMass DemandCore
LightCore Intervals Transport Redistribute BalancedCore PowerSpread
FamilySpread Packets Assembly TransferPlan PacketReduction WireGraph
Wiring WireReduction Causal Compose Allocate Itinerary
Connecting Boxes CodedReduction Counting Sharp""".split()
TENSOR = """ThreeLegs SingleLabel BlockTensor BlockSublevel RowPrice RankPrice
Midpoint SmallRank Barrier Detection Resolvent Interpolation
Dilation Specialize Reach Space Rows Lift
Arrivals Rounds Realize Cost Orders Parameters
ScaleCost Converse Amalgamation ChangeField FixedCharacteristic Section
Additive CoordinatesAdd Flatten GroupFloor Cut CutBound
Uniform UniversalGroup""".split()
EXTRA = "Padding Sharing Serve Traffic Residues Calendar Pipeline Streaming DeliveryTheorem ExternalOnly Charges EdgeCap Endpoint Asymptotic".split()
BRIDGE = ["Convex", "Conclusions", "Frequency", "Rare", "Alphabets"]

# The two entry modules import the full 84-file closure used by the port.
BATCHED = ["OAI.LinearAlgebra.FiniteFourier." + name
           for name in ("BatchedCoordinates", "BatchedGeometry")]
PLANE = ["OAI.LinearAlgebra.FiniteFourier." + name
         for name in ("RadialPlaneLaws", "RectangleWidth")]


def write(out, name, text):
    payload = text.encode()
    (out/(name + ".lean")).write_bytes(payload)
    print(sha256(payload).hexdigest(), " " + name + ".lean")


def batch(out, name, imports, directory, modules, base):
    if set(modules) != {p.stem for p in (ROOT/directory).glob("*.lean")}:
        raise ValueError("Incomplete module inventory: " + directory)
    parts = ["import " + i + "\n" for i in imports]
    seen = set(base)
    for m in modules:
        source = (ROOT/directory/(m+".lean")).read_text()
        for i in re.findall(r"^import (\S+)", source, flags=re.M):
            if not i.startswith("Mathlib.") and i not in seen:
                raise ValueError(f"Missing dependency {i} of {m}")
        seen.add(m)
        body = re.sub(r"^import [^\n]+\n", "", source, flags=re.M)
        parts.extend((f"\nsection Mod{m}\n", body, "\n"))
        if "noncomputable section" in body:
            parts.append("end\n")
        parts.append(f"end Mod{m}\n")
    write(out, name, "".join(parts))


def build(out, native):
    out.mkdir(exist_ok=True, parents=True)
    batch(out, "CausalProof", ["Mathlib"], "lean", CAUSAL, [])
    batch(out, "TensorProof", ["CausalProof"] + (BATCHED if native else ["TensorInput4"]),
          "tensor", TENSOR, ["TensorInput3", "TensorInput4", "Counting"])
    batch(out, "PlaneConsequences", ["TensorProof"] + (PLANE if native else ["PlaneGeometry"]),
          "bridge", BRIDGE, ["PlaneGeometry", "UniversalGroup", "Sharp"])
    prime = "OAI.LinearAlgebra.FiniteFourier.PrimeBound" if native else "PrimeGroup3"
    batch(out, "FourierConstruction", ["Mathlib", prime], "../lean", BASE,
          ["PrimeGroup0", "PrimeGroup3"])
    batch(out, "OrdersAndTraffic", ["FourierConstruction", "CausalProof"], "orders",
          SHAPE + EXTRA, ["Partners", "Main", "Counting", "Sharp"])
    batch(out, "JointResult", ["OrdersAndTraffic", "PlaneConsequences"], "joint",
          ["Combined", "Quota"], ["Asymptotic", "Alphabets"])
    if native:
        write(out, "NativeUse", (ROOT/"native"/"EveryField.lean").read_text())


def reports(src, log):
    expected = re.findall(r"^#print axioms (\S+)", src.read_text(), re.M)
    if not expected:
        raise ValueError("Missing axiom checks in " + str(src))
    data = re.sub(r",\n +(?=(?:propext|Classical\.choice|Quot\.sound)\b)", ", ", log.read_text())
    found = re.findall(r"^'([^']+)' (?:depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound)"
                       r"(?:, (?:propext|Classical\.choice|Quot\.sound))*\]|does not depend on any axioms)$",
                       data, re.M)
    if found != expected or re.search(r"sorry|error:", data):
        raise ValueError("Diagnostic or unexpected dependencies in " + str(log))
    print(f"{src.name}: {len(found)} checked reports")


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--audit":
        reports(Path(sys.argv[2]), Path(sys.argv[3]))
    else:
        parser = ArgumentParser()
        parser.add_argument("out", type=Path)
        parser.add_argument("--native", action="store_true")
        args = parser.parse_args()
        build(args.out, args.native)

