(** Read a compact product in the terminal query itself. The general
    formation rule takes residual observations of the two earlier children.
    The closed two-sort product needs only the actual two replacement rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticHereditaryFunctionLeaves ArithmeticFusedBinderAssembly ArithmeticFusedBinderOutputs ArithmeticSupportedLiftResult
 ArithmeticLiftedEnvironmentSyntax ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureModalWorld ArithmeticFusedFutureModalProducts ArithmeticFusedFutureEntry
 ArithmeticFusedResidualObservation ArithmeticFusedGradedPaths ArithmeticFusedInsertionPaths
 ArithmeticFusedFutureInsertionLeaves ArithmeticFusedPathAnnotation ArithmeticTypingOffsetOrigin
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters ArithmeticNormalizedProgram
 ArithmeticFusedTerminalProductSorts ArithmeticFusedTerminalProductRows.
Module ArithmeticFusedTerminalProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module M:=ArithmeticFusedFutureModalWorld.ArithmeticFusedFutureModalWorld.
Module T:=ArithmeticFusedFutureModalProducts.ArithmeticFusedFutureModalProducts.
Local Abbreviation world:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation run:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation sort:=(unary TSort).
Local Abbreviation s0:=(sort (nc 0)).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation path:=ArithmeticFusedGradedPaths.path.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation ctx P n D:=(fact (Q.scope_table (W.core P)) (Succ (Q.scope_bound (W.core P))) Context [n;D]).
Local Abbreviation orig P op xs:=(fact (Q.src_original (W.core P)) (Succ (Q.src_bound (W.core P))) op xs).
Local Abbreviation grd P r i:=(orig P Natural [r;i]).
Local Abbreviation quote P n A j:=(fact (Q.src_aux (W.core P)) (Succ (Q.src_bound (W.core P)))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;A;j;A]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].

Definition sorted G K r n E a v (m:derives G (conditions K)) (row:derives G (run K r n E (sort a) v)):
 derives G (Eq (sort a) v).
Proof. exact (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker K) r n E a v
    (ArithmeticFusedBinderAssembly.functional _ _ m) row). Defined.
Definition closed G s v w Z (ready:R.ready G s v w Z) K r E u V
 (active:derives G (Le (Succ Zero) (duration s))) (m:derives G (conditions K))
 (subject:derives G (run K r (depth v) E (pi s0 s0) u))
 (classifier:derives G (run K r (depth v) E (sort (nc 1)) V)):
 derives G (W.all (world s v) (depth v) (context v) u V).
Proof. eapply ArithmeticFusedFutureGuardedLeaves.values;[exact (ArithmeticFusedTerminalProductRows.sorts G K r (depth v) E (nc 0) (nc 0) u m subject)|
 exact (sorted _ _ _ _ _ _ _ m classifier)|]. eapply ArithmeticFusedFutureGuardedLeaves.restrict;
 exact (ArithmeticFusedTerminalProductSorts.product _ _ _ _ _ ready active).
Defined.
Definition closed_at G s v w Z (ready:R.ready G s v w Z) K r E u V d I k X y B
 (active:derives G (Le (Succ Zero) (duration s))) (m:derives G (conditions K))
 (subject:derives G (run K r (depth v) E (pi s0 s0) u)) (classifier:derives G (run K r (depth v) E (sort (nc 1)) V))
 (ask:derives G (W.possible (world s v) (depth v) (context v) u V d I k X y B)):
 derives G (ty (interpretation s) (Add (depth v) d) X y B).
Proof. exact (W.use G (world s v) (depth v) (context v) u V d I k X y B
  (closed G s v w Z ready K r E u V active m subject classifier) ask). Defined.

Definition reached G p seed g a e n D L H av ai bv bi cv ci script from_L from_H
 (model:derives G (ArithmeticTypingOffsetSetup.conditions (W.core p)))
 (paid:derives G (Le (Add a e) (W.reach p)))
 (bn:derives G (Le n (W.price p))) (bL:derives G (Le L (W.price p)))
 (sc:derives G (ctx p n D)) (sx:derives G (ctx p (Succ n) (ext D L)))
 (nf:derives G (ArithmeticFusedPathAnnotation.normal (W.core p) n L)) (read_L:derives G (quote p n L script))
 (ga:derives G (grd p av ai)) (gb:derives G (grd p bv bi)) (gc:derives G (grd p cv ci))
 (ba:derives G (Le (sort av) (Q.src_bound (W.core p)))) (bb:derives G (Le (sort bv) (Q.src_bound (W.core p))))
 (mx:derives G (orig p Maximum [Succ ai;bi;ci]))
 (ann:derives G (O.validity p seed g from_L))
 (body:derives G (O.validity p seed (Succ g) from_H))
 (pa:derives G (path p seed g from_L (node a n D L (sort av))))
 (pb:derives G (path p seed (Succ g) from_H (node a (Succ n) (ext D L) H (sort bv)))):
 derives G (W.all (O.window p e) n D (pi L H) (sort cv)).
Proof.
 pose proof (O.select _ _ _ _ _ _ _ _ (O.observe _ _ _ _ _ _ _ _ _ _ ann pa) paid) as dom.
 pose proof (O.select _ _ _ _ _ _ _ _ (O.observe _ _ _ _ _ _ _ _ _ _ body pb) paid) as cod.
 apply (T.product G (M.Retained (O.window p e)) n D L H av ai bv bi cv ci script);[exact model|].
 unfold T.data,T.domain,T.codomain;repeat first [assumption|apply and_intro].
Defined.
End ArithmeticFusedTerminalProduct.
Print Assumptions ArithmeticFusedTerminalProduct.closed_at.
Print Assumptions ArithmeticFusedTerminalProduct.reached.
