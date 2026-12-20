"""Resolve names exposed by grouped imports, checking the original dependency graph."""
from __future__ import annotations

import re

PREFIX = "OAI.Computability.BorderVNP."

# Each row records the source of the intended name, a competing module
# outside the original imports (if applicable), and the literal substitution.
SCOPES = {
    "CubePhysicalAlignedTally": (
        "DiagonalTallyRAMBroadcast", "CubePhysicalDeclarationWords",
        "(broadcast arena.width rows)",
        "(DiagonalTallyRAM.broadcast arena.width rows)"),
    "DiagonalExternalFragmentCover": (
        "PackedDirectory", "CellSparseExteriorBatchRow",
        "def liveQuads (d : Layout)",
        "def liveQuads (d : Directory.Layout)"),
    "CubePhysicalNativeTally": (
        "DiagonalTallyRAMBroadcast", "CubePhysicalDeclarationWords",
        "(broadcast arena.width rows)",
        "(DiagonalTallyRAM.broadcast arena.width rows)"),
    "CubeTeamRowInverse": (
        "CubeTeamRowPrepare", "DiagonalResidueRAMStage",
        "DiagonalResidueRAM TeamRowPrepare",
        "TeamRowPrepare\nopen DiagonalResidueRAM hiding prepare"),
    "DiagonalSignedDemandPacket": (
        "TeamScales", "CrossingRate",
        "open Crossing ",
        "open Crossing hiding width\nopen "),
    "DiagonalTallyMaterialize": (
        "DiagonalTallyGather", "DiagonalResidueRAMGather",
        "RoutingISA DiagonalResidueRAM DiagonalTallyGather",
        "RoutingISA DiagonalTallyGather\nopen DiagonalResidueRAM hiding gather"),
    "DiagonalTallyPacketLookup": (
        "DiagonalTallyGather", "DiagonalResidueRAMGather",
        "RoutingISA DiagonalResidueRAM DiagonalTallyGather",
        "RoutingISA DiagonalTallyGather\nopen DiagonalResidueRAM hiding gather"),
    "PackedBankHookWordRoom": (
        "TeamScales", "CrossingRate",
        "open Crossing ",
        "open Crossing hiding width\nopen "),
    "PackedBankSelectedWordRoom": (
        "TeamScales", "CrossingRate",
        "open Crossing ",
        "open Crossing hiding width\nopen "),
    "PackedFinalAssignedRetained": (
        "TeamScales", "CrossingRate",
        "open Filter Crossing Shortening",
        "open Filter\nopen Crossing hiding width\nopen Shortening"),
    "PackedFinalCellClock": (
        "TeamScales", "CrossingRate",
        "open Filter Crossing Shortening",
        "open Filter\nopen Crossing hiding width\nopen Shortening"),
    "PackedFinalCellSparseClock": (
        "TeamScales", "CrossingRate",
        "open Filter Crossing Shortening",
        "open Filter\nopen Crossing hiding width\nopen Shortening"),
    "PackedFinalCellSupplement": (
        "TeamScales", "CrossingRate",
        "open Filter Crossing Shortening",
        "open Filter\nopen Crossing hiding width\nopen Shortening"),
    "PackedHistoryBoundaryPoints": (
        "CoverAddressCoding", "CrossingRate",
        "Shortening.PublicRelative Crossing Cover Cover.AddressCircuit Epoch",
        "Shortening.PublicRelative\nopen Crossing hiding width\nopen Cover Cover.AddressCircuit Epoch"),
    "PackedHistoryNormalizedGridShape": (
        "ShortenEpochDirections", None,
        "Cover Epoch Packing Shortening.PublicCapacity",
        "Cover BorderVNP.Epoch Packing Shortening.PublicCapacity"),
    "PackedHistorySubdivisionSites": (
        "CoverAddressCoding", "CrossingRate",
        "open Crossing Cover Cover.AddressCircuit Epoch StackFrame RationalHitting",
        "open Crossing hiding width\nopen Cover Cover.AddressCircuit Epoch StackFrame RationalHitting"),
    "PackedNativeDemandLabels": (
        "TeamScales", "CrossingRate",
        "open Crossing ",
        "open Crossing hiding width\nopen "),
    "PackedRoutingLabelBudget": (
        "TeamScales", "CrossingRate",
        "open Crossing ",
        "open Crossing hiding width\nopen "),
    "PackedSelectedSeedRanges": (
        "TeamScales", "CrossingRate",
        "open Crossing ",
        "open Crossing hiding width\nopen "),
    "PackedSelectedTreeWork": (
        "TeamScales", "CrossingRate",
        "open Crossing ",
        "open Crossing hiding width\nopen "),
    "PackedSubdivisionIncoming": (
        "PackedInheritedPlacementTies", "CrossingRate",
        "open Crossing Placement",
        "open Crossing hiding width\nopen Placement"),
    "PackedTerminalCandidate": (
        "ShortenPublicEndpointSemantics", "PackedHistoryCorrect",
        "have names : Represents p.pack.layout",
        "have names : PublicEndpoints.Represents p.pack.layout"),
    "PackedTerminalEndpointFields": (
        "ShortenPublicEndpointSemantics", "PackedHistoryCorrect",
        "(names : Represents N site edge dummy (x ∘ read))",
        "(names : Shortening.PublicEndpoints.Represents N site edge dummy (x ∘ read))"),
    "PackedTerminalMoveFrame": (
        "CoverAddressCoding", "CrossingRate",
        "Epoch Crossing Shortening StackFrame RationalHitting",
        "Epoch\nopen Crossing hiding width\nopen Shortening StackFrame RationalHitting"),
    "PackedTerminalSelection": (
        "CoverAddressCoding", "CrossingRate",
        "open PublicEndpoints Crossing",
        "open PublicEndpoints\nopen Crossing hiding width"),
    "ResidueEntryCircuitIndex": (
        "ParseBatchWordArithmetic", "ResidueFourierCount",
        "ParseRecords ResidueBox ResidueFourier",
        "ParseRecords ResidueBox\nopen ResidueFourier hiding wordValue"),
    "ShortenPublicMotionBin": (
        "CoverAddressCoding", "CrossingRate",
        "Hecke Epoch Crossing Framed PackMotions",
        "Hecke Epoch\nopen Crossing hiding width\nopen Framed PackMotions"),
    "ShortenPublicPreBatch": (
        "CoverAddressCoding", "CrossingRate",
        "PublicSegments Crossing\n",
        "PublicSegments\nopen Crossing hiding width\n"),
}


# An additional parser in the merged imports treats "as" as a keyword.
# Quote just this identifier, keeping the same Lean name, never in comments.
ESCAPE = {"FiniteEvaluatorPrepareReportsBatch": 3, "FiniteEvaluatorTaskCubeRun": 5,
          "FiniteDiagonalCellTraceCopied": 5, "FiniteEvaluatorTaskCubeChoices": 1,
          "FiniteEvaluatorOwnedContinuation": 2, "PackedBottomBoxValue": 2,
          "PackedBottomWeightedValue": 1}


# The same elaborator's second keyword also occurs as a local variable.
ESCAPE_ARGUMENTS = {
    "DiagonalCalendarOriginalFieldWriter": 4,
    "DiagonalCalendarOriginalHostCoordinate": 2,
    "DiagonalCalendarOriginalHostVisit": 6,
    "DiagonalChosenReportOnOriginalReturn": 2,
    "DiagonalOriginalHostSiblingArguments": 4,
    "DiagonalCalendarLookupBeforeEmission": 2,
    "DiagonalSelectedCalendarPaidEmissionTerm": 11,
}


def resolve(name, body, ancestry, indices):
    # A term elaborator reserves "fields" in all its importers. This
    # includes unrelated files in a grouped build. Give just the literal
    # token a unique spelling in the parser and in its one invocation.
    grammar = {
        "DiagonalNativeHostGeometryTerm": 'install:ident "fields" rectangle:term:max',
        "DiagonalCalendarSuppliedHostSource": 'exactHostGeometry% native fields model.1',
    }
    if name.startswith(PREFIX) and name[len(PREFIX):] in grammar:
        pattern = grammar[name[len(PREFIX):]]
        if body.count(pattern) != 1:
            raise ValueError(f"Review geometry syntax in {name}")
        return body.replace(pattern, pattern.replace("fields", "hostCircuitFields"))
    if name == "OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarReturnWord":
        if body.count("| cons a as =>") != 1:
            raise ValueError("Review return word binder")
        return body.replace("| cons a as =>", "| cons a «as» =>")
    if name == "OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementDisk":
        if body.count("@support A") != 2:
            raise ValueError("Review the two permutation supports")
        return body.replace("@support A", "@Equiv.Perm.support A")
    # In several hyperbolic graph lemmas, convert closes the goal here.
    # Keep the whole conversion, dropping only the unreachable final steps.
    redundant = {
        "OAI.Geometry.HyperbolicGroups.ActualLayers": ("face", "  rw [← ht] at hh"),
        "OAI.Geometry.HyperbolicGroups.ActualRawAccount": ("index", "  have ht : Fintype.card"),
        "OAI.Geometry.HyperbolicGroups.RelativeRawAccount": ("index", "  have ht : Fintype.card"),
    }
    if name == "OAI.Geometry.HyperbolicGroups.RelativeLayers":
        last = "    convert h0 using 1\n"
        suffix = last + "    congr 1\n    ext face\n    simp\n"
        if body.count(suffix) != 2:
            raise ValueError("Review the two relative conversions")
        return body.replace(suffix, last)
    if name in redundant:
        binder, after = redundant[name]
        last = "    convert h0 using 1\n"
        suffix = last + f"    congr 1\n    ext {binder}\n    simp\n" + after
        if body.count(suffix) != 1:
            raise ValueError(f"Review the conversion in {name}")
        return body.replace(suffix, last + after)

    stem = name[len(PREFIX):] if name.startswith(PREFIX) else ""
    if stem in ESCAPE or stem in ESCAPE_ARGUMENTS:
        token, expected = ("as", ESCAPE[stem]) if stem in ESCAPE else ("arguments", ESCAPE_ARGUMENTS[stem])
        pieces = re.split(r'(/-.*?-/|--[^\n]*|"[^"]*")', body, flags=re.S)
        count = 0
        for i in range(0, len(pieces), 2):
            pieces[i], n = re.subn(rf"\b{token}\b", f"«{token}»", pieces[i])
            count += n
        if count != expected:
            raise ValueError(f"Review quoted identifiers in {name}: {count}")
        return "".join(pieces)
    if not name.startswith(PREFIX) or name[len(PREFIX):] not in SCOPES:
        return body
    source, extra, old, new = SCOPES[name[len(PREFIX):]]
    if not ((ancestry >> indices[PREFIX + source]) & 1):
        raise ValueError(f"Undeclared source for {name}: {source}")
    if extra and (ancestry >> indices[PREFIX + extra]) & 1:
        raise ValueError(f"The competing name is in the original imports of {name}: {extra}")
    if body.count(old) != 1:
        raise ValueError(f"Review the source text of {name}")
    return body.replace(old, new)
