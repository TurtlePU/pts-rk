(** Two genuine syntax tables compute the same lifted argument and the
    same ordinary substitution under its retained binder, at any cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticShiftFunctionality ArithmeticSubstitutionFunctionality ArithmeticModelCarrier ArithmeticOriginalModelExistence.
Module ArithmeticFusedSymbolicBinderAgreement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Definition step W R k U t a x:=And (fact R (Succ W) Shift [Zero;U;a])(fact R (Succ W) Substitute [Succ k;a;t;x]).
Lemma step_ren W R k U t a x f:rename_formula f (step W R k U t a x)=step (rn f W)(rn f R)(rn f k)(rn f U)(rn f t)(rn f a)(rn f x).
Proof. unfold step;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Definition transfer G W R V T k U t a x (mw:derives G (model W R (Succ W)))(mv:derives G (model V T (Succ V)))(le:derives G (Le W V))
 (r:derives G (step W R k U t a x)):derives G (step V T k U t a x).
Proof. apply and_intro;eapply ArithmeticModelCarrier.original_fact;[exact le|exact mw|exact mv|exact (and_left _ _ _ r)|
 exact le|exact mw|exact mv|exact (and_right _ _ _ r)]. Defined.
Definition agree G W R k U t a x b y (m:derives G (model W R (Succ W)))(u:derives G (step W R k U t a x))
 (v:derives G (step W R k U t b y)):derives G (And (Eq a b)(Eq x y)).
Proof.
 pose (e:=ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ m (and_left _ _ _ u)(and_left _ _ _ v)).
 apply and_intro;[exact e|]. eapply (ArithmeticSubstitutionFunctionality.substitution_unique G W R (Succ k)b t);[exact m| |exact (and_right _ _ _ v)].
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ u)];repeat first [split|exact tt|exact e|apply eq_reflexivity].
Defined.
Definition across G W R V T k U t a x b y (mw:derives G (model W R (Succ W)))(mv:derives G (model V T (Succ V)))
 (u:derives G (step W R k U t a x))(v:derives G (step V T k U t b y)):derives G (And (Eq a b)(Eq x y)).
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (Add W V)(Succ(Add W V)))|].
 unfold shift_formula;cbn [rename_formula]. set (Z:=Add (rn S W)(rn S V)).
 match goal with |-derives (?A::?H) _=>pose (mz:=and_right _ _ _ (here H A)) end.
 pose proof (renaming _ _ S mw) as m0;rewrite model_rename in m0;pose proof (renaming _ _ S mv) as m1;rewrite model_rename in m1.
 pose proof (renaming _ _ S u) as su;rewrite step_ren in su;pose proof (renaming _ _ S v) as sv;rewrite step_ren in sv.
 eapply (agree _ Z (Var 0));[exact mz|eapply transfer;[apply under;exact m0|exact mz|apply ArithmeticAdditionCancellation.extend_right|apply under;exact su]|
 eapply transfer;[apply under;exact m1|exact mz|apply ArithmeticDigitBounds.extend_left|apply under;exact sv]].
Defined.
End ArithmeticFusedSymbolicBinderAgreement.
Print Assumptions ArithmeticFusedSymbolicBinderAgreement.across.
