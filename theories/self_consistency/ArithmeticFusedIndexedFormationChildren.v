(** The exact frame and answers to use for the earlier structural rows.
    All replacements are observed in the one frozen terminal worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameLift ArithmeticFusedZeroFrameOpening ArithmeticFusedZeroFrameProvider
 ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroStructuralInputs ArithmeticFusedZeroStructuralExecution ArithmeticFusedZeroTypedApplication
 ArithmeticFusedReturnedClassifier ArithmeticFusedCompactVariableOrigin ArithmeticFusedBinderAssembly ArithmeticHereditaryFunctionality
 ArithmeticHereditaryFunctionLeaves ArithmeticFusedSpineBinder ArithmeticFusedZeroHead ArithmeticLiftedEnvironmentSyntax.
Module ArithmeticFusedIndexedFormationChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module L:=ArithmeticFusedZeroFrameLift.ArithmeticFusedZeroFrameLift.
Module I:=ArithmeticFusedZeroStructuralInputs.ArithmeticFusedZeroStructuralInputs.
Module V:=ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Module M:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Local Abbreviation rn:=rename_term.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation ext:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation ty:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation item:=ArithmeticFusedZeroTypedApplication.point.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Definition at_named G O N Q r k C n D E t A x V y (eq:derives G (Eq x y))
 (h:derives G (item O N Q r k C n D E t A x V)):derives G (item O N Q r k C n D E t A y V).
Proof.
 pose proof (eq_subst G x y (ArithmeticTypedReplacementSyntax.point (up_parameters 1 O) (up_parameters 1 Q)
 (shift_term (worker_bound N)) (shift_term (worker_table N)) (shift_term r) (shift_term k) (shift_term C) (shift_term n)
 (shift_term D) (shift_term E) (shift_term t) (shift_term A) (Var 0) (shift_term V))) as h0.
 unfold inst,up_parameters in h0;change (fun i=>1+i) with Datatypes.S in h0.
 rewrite !ArithmeticTypedReplacementSyntax.point_subst,!parameters_inst,!instantiate_shift_term in h0;exact (h0 eq h).
Defined.
Definition choose G F0 v r p X (C:I.context G F0 v r p)
 (ann:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (p 2) X)):
 derives G (L.lifted F0 (p 0) (p 1) (p 2) (v 12) (v 13) (v 14) X).
Proof.
 eapply (V.pair G F0 v (p 0) (p 1) (p 2) (sort (p 7)));
 [exact (ArithmeticFusedZeroFrameActions.use G F0 v _ _ _ _ (I.small C) (I.source C I.DomainIH) (I.frame C)
  (I.annotation _ _ _ _ _ C))|].
 intros H f mv x ax raw;rewrite L.lifted_rename.
 rewrite ArithmeticArgumentPruning.unary_rename in raw.
 pose (F':=F.rename_family f F0). pose (p':=I.pmap f p). pose (v':=I.pmap f v).
 pose (C':=I.lifted_context _ _ _ mv _ _ _ _ C).
 pose proof (mv _ ann) as yy;rewrite replaced_rename in yy.
 assert (same:derives H (Eq x (rn f X))) by
 (eapply (ArithmeticHereditaryFunctionality.replace_unique H (ArithmeticFusedBinderAssembly.worker (F.terminal F')) Zero
   (v' 12) (v' 14) (p' 2));[exact (ArithmeticFusedBinderAssembly.functional _ _ (I.fixed C' M.terminal_model))|field raw|exact yy]).
 eapply (I.supply C H f mv v' (p' 0) (p' 1) (p' 2) (rn f X) ax (p' 7) (p' 8) (I.bctx p') (p' 3) (sort (p' 9)));
 [exact (I.frame C')|exact (I.source C' I.DomainType)|exact (I.source C' I.RangeType)|exact (I.annotation _ _ _ _ _ C')|
  exact (I.source C' I.DomainGrade)|].
 eapply (at_named H (F.classes F') (F.terminal F') (F.destination F') Zero (p' 0) (p' 1) (v' 12) (v' 13) (v' 14)
  (p' 2) (sort (p' 7)) x ax (rn f X));[exact same|exact raw].
Defined.
Definition formed N Q n D E t a u:=And (replaced N Zero n E t u)
 (And (replaced N Zero n E (sort a) (sort a)) (ty Q n D u (sort a))).
Lemma formed_ren N Q n D E t a u f:rename_formula f (formed N Q n D E t a u)=
 formed (rename_parameters f N) (rename_parameters f Q) (rn f n) (rn f D) (rn f E) (rn f t) (rn f a) (rn f u).
Proof. unfold formed;cbn [rename_formula];rewrite !replaced_rename,ArithmeticFusedCompactVariableOrigin.typed_ren,
 ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition named_sort G F0 k C n D E t a u (m:derives G (conditions (F.terminal F0)))
 (rp:derives G (replaced (F.terminal F0) Zero n E t u)) (out:derives G (F.result F0 k C t (sort a) n D E)):
 derives G (formed (F.terminal F0) (F.destination F0) n D E t a u).
Proof.
 pose (v:=fun j:nat=>match j with 12=>n|13=>D|_=>E end).
 eapply (V.pair G F0 v k C t (sort a));[exact out|].
 intros H f mv y b raw;rewrite formed_ren;rewrite ArithmeticArgumentPruning.unary_rename in raw.
 pose (F':=F.rename_family f F0). pose (N:=F.terminal F').
 pose proof (mv _ m) as mk;rewrite conditions_rename in mk.
 pose proof (mv _ rp) as rr;rewrite replaced_rename in rr.
 assert (ss:derives H (replaced N Zero (rn f n) (rn f E) (sort (rn f a)) (sort (rn f a)))).
 { pose proof (ArithmeticHereditaryFunctionLeaves.sort_value H (ArithmeticFusedBinderAssembly.worker N) Zero (rn f n) (rn f E)
   (rn f a) b (ArithmeticFusedBinderAssembly.functional _ _ mk) (and_left _ _ _ (and_right _ _ _ raw))) as eq.
   eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ raw))].
   do 4 (split;[apply eq_reflexivity|]);split;[apply symmetry;exact eq|exact tt]. }
 apply and_intro;[exact rr|apply and_intro;[exact ss|]].
 exact (ArithmeticFusedReturnedClassifier.exact_point H (F.classes F') N (F.destination F') Zero (rn f k) (rn f C)
 (rn f n) (rn f D) (rn f E) (rn f t) (sort (rn f a)) (rn f u) (sort (rn f a)) y b mk raw rr ss).
Defined.
Definition domain G F0 v r p X (C:I.context G F0 v r p)
 (ann:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (p 2) X)):
 derives G (formed (F.terminal F0) (F.destination F0) (v 12) (v 13) (v 14) (p 2) (p 7) X).
Proof. eapply (named_sort G F0 (p 0) (p 1));[exact (I.fixed C M.terminal_model)|exact ann|].
 exact (ArithmeticFusedZeroFrameActions.use _ _ _ _ _ _ _ (I.small C) (I.source C I.DomainIH) (I.frame C) (I.annotation _ _ _ _ _ C)).
Defined.
Definition range G F0 v r p z X B (C:I.context G F0 v r p)
 (bs:forall j,j<13->derives G (Le (z j) (F.box F0)))
 (ch:derives G (L.at_child F0 z (p 0) (p 1) (p 2) (v 12) (v 13) (v 14) X))
 (rp:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (pi (p 2) (p 3)) (pi X B))):
 derives G (formed (F.terminal F0) (F.destination F0) (Succ (v 12)) (ext (v 13) X) (lift (z 12)) (p 3) (p 9) B).
Proof.
 eapply (named_sort G F0 (Succ (p 0)) (I.bctx p));[exact (I.fixed C M.terminal_model)| |].
 - exact (and_right _ _ _ (ArithmeticFusedSpineBinder.children G (F.terminal F0) false Zero (v 12) (v 14) (z 12)
    (p 2) (p 3) X B (I.fixed C M.terminal_model) (and_right _ _ _ ch) rp)).
 - exact (L.under G F0 z (p 0) (p 1) (p 2) (v 12) (v 13) (v 14) X (p 3) (sort (p 9))
    bs ch (I.container C) (I.range _ _ _ _ _ C) (I.source C I.RangeIH)).
Defined.
Definition abstraction G F0 v p z X u B (C:I.context G F0 v I.Abstraction p)
 (bs:forall j,j<13->derives G (Le (z j) (F.box F0)))
 (ch:derives G (L.at_child F0 z (p 0) (p 1) (p 2) (v 12) (v 13) (v 14) X))
 (rl:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (lam (p 2) (p 4)) (lam X u)))
 (rp:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (pi (p 2) (p 3)) (pi X B))):
 derives G (And (replaced (F.terminal F0) Zero (Succ (v 12)) (lift (z 12)) (p 4) u)
 (ty (F.destination F0) (Succ (v 12)) (ext (v 13) X) u B)).
Proof.
 pose proof (and_right _ _ _ (ArithmeticFusedSpineBinder.children G (F.terminal F0) true Zero (v 12) (v 14) (z 12)
    (p 2) (p 4) X u (I.fixed C M.terminal_model) (and_right _ _ _ ch) rl)) as rb.
 apply and_intro;[exact rb|].
 pose proof (and_left _ _ _ (range _ _ _ _ _ _ _ _ C bs ch rp)) as rc.
 pose proof (ArithmeticFusedZeroHead.second G (F.terminal F0) ArithmeticBinaryConstructors.LamNode (p 0) (p 2) (p 4)
   (I.fixed C M.terminal_model) (I.source C I.ParentNormal)) as nf.
 eapply (ArithmeticFusedReturnedClassifier.exact_result G (F.classes F0) (F.terminal F0) (F.destination F0)
   (F.width F0) Zero (Succ (p 0)) (I.bctx p) (Succ (v 12)) (ext (v 13) X) (lift (z 12))
   (p 4) (p 3) u B);[exact (I.fixed C M.terminal_model)| |exact rb|exact rc].
 exact (L.under G F0 z (p 0) (p 1) (p 2) (v 12) (v 13) (v 14) X (p 4) (p 3)
    bs ch (I.container C) nf (I.source C I.BodyIH)).
Defined.
End ArithmeticFusedIndexedFormationChildren.
Print Assumptions ArithmeticFusedIndexedFormationChildren.choose.
Print Assumptions ArithmeticFusedIndexedFormationChildren.range.
Print Assumptions ArithmeticFusedIndexedFormationChildren.abstraction.
