(** The existential substitutions at a reachable variable already contain
    the scope and size bounds for original variable typing. Only the
    corresponding lookup or the selected operand judgment remains. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticFusedSymbolicCapturedFrontier ArithmeticFusedSymbolicCapturedRoot ArithmeticFusedSymbolicVariableSource ArithmeticFusedSymbolicVariableDepth
 ArithmeticFusedSymbolicVariableTarget ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicSortedSite ArithmeticFusedSymbolicSortedLeaves
 ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicSortedGraph ArithmeticDiscreteOrder ArithmeticTermTowerBounds ArithmeticTypingContext.
Module ArithmeticFusedSymbolicVariablePoints.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation live:=ArithmeticFusedSymbolicCapturedFrontier.live. Local Abbreviation st:=ArithmeticFusedSymbolicSortedSite.state.
Local Abbreviation needs:=ArithmeticFusedSymbolicVariableTarget.obligations. Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation path:=ArithmeticFusedSymbolicSortedGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSortedGraph.vertex.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Definition full G Q Z p q r t x h y j rounds H K s D C a
 (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))
 (site:derives G (live Q Z p q (ArithmeticFusedSymbolicCapturedRoot.root Q r t x h y j rounds H K)s D C))(shape:derives G (Eq(s 4)(var a)))
 (solve:needs G Q Z (s 0)(s 1)(s 2)(s 3)a(s 5)(s 6)(s 7)(s 8)D(s 11)):derives G (ty Z (s 0)D(s 8)(s 11)).
Proof.
 pose (ss:=and_left _ _ _ site). pose (bs:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ ss).
 pose (cap:=ArithmeticTermTowerBounds.increasing 128 G (normal_bound Q)).
 pose (cut:=ArithmeticFusedSymbolicVariableDepth.initial G Q p q r t x h y j rounds H K s D (and_left _ _ _ (and_right _ _ _ site))).
 pose (op:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ss))).
 eapply (ArithmeticFusedSymbolicVariableTarget.physical G Q Z (s 0)(s 1)(s 2)(s 3)(s 4)a(s 5)(s 6)(s 7)(s 8)D(s 11)mq mz incl pay).
 - eapply transitive;[exact (and_left _ _ _ bs)|exact cap].
 - eapply ArithmeticFusedSymbolicTargetWindow.bound;[field site|field bs].
 - eapply transitive;[exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ bs)))|exact cap].
 - eapply transitive;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ bs)))|exact cap].
 - exact (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ cut).
 - eapply ArithmeticTypingContext.typing_context;[exact (normal_model _ _ mz)|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ site))))].
 - exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ ss)))).
 - exact (and_left _ _ _ (and_left _ _ _ op)).
 - exact shape.
 - exact solve.
Qed.
Definition sorted G Q Z p r s n0 a (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))
 (root:derives G (st Q Z p r))(base:derives G (depth n0(r 3)(r 1)))(hit:derives G (path Q Z p (vertex r)s))
 (site:derives G (st Q Z p s))(shape:derives G (Eq(s 5)(var a)))
 (solve:needs G Q Z (s 1)(s 2)(s 3)(s 4)a(srt(s 6))(s 7)(s 8)(s 9)(s 12)(srt(s 6))):derives G (ArithmeticFusedSymbolicSortedSite.result Z s).
Proof.
 pose (src:=ArithmeticFusedSymbolicSortedLeaves.source _ _ _ _ _ site).
 pose (row:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ site)))).
 pose (bs:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Succ(s 1);s 2;s 5;srt(s 6)] i src)).
 pose (rs:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [s 1;s 7;s 8;s 9] i (and_right _ _ _ row))).
 pose (cap:=ArithmeticTermTowerBounds.increasing 128 G (normal_bound Q)).
 pose (cut:=ArithmeticFusedSymbolicVariableDepth.sorted _ _ _ _ _ _ _ root base hit).
 eapply (ArithmeticFusedSymbolicVariableTarget.physical G Q Z (s 1)(s 2)(s 3)(s 4)(s 5)a(srt(s 6))(s 7)(s 8)(s 9)(s 12)(srt(s 6))mq mz incl pay).
 - exact (transitive _ _ _ _ (rs 0)cap).
 - eapply ArithmeticFusedSymbolicTargetWindow.bound;[field site|exact (bs 1)].
 - exact (transitive _ _ _ _ (bs 3)cap).
 - exact (transitive _ _ _ _ (rs 3)cap).
 - exact (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ cut).
 - field site.
 - exact src.
 - exact row.
 - exact shape.
 - exact solve.
Qed.
End ArithmeticFusedSymbolicVariablePoints.
Print Assumptions ArithmeticFusedSymbolicVariablePoints.full.
Print Assumptions ArithmeticFusedSymbolicVariablePoints.sorted.
