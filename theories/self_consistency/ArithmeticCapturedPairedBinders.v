(** Pair the projected lambda and dependent-product readbacks. Both traverse
    the same annotation and lift the same argument at the same cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedSourcePackets
 ArithmeticHereditaryNormalSetup ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows ArithmeticCapturedBetaEndpoint ArithmeticSubstitutionFunctionality ArithmeticShiftFunctionality ArithmeticFactTransport
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticParallelPassObservation ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticDomainSyntax.
Module ArithmeticCapturedPairedBinders.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation binder:=ArithmeticCapturedBinderRead.binder.
Local Abbreviation script:=ArithmeticCapturedBinderRead.script.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs).
Local Abbreviation shift Q a b:=(raw Q Shift [Zero;a;b]).
Definition fields Q lam n k a A B x d z (p:nat->term):=And (Eq x (binder lam (p 1)(p 2)))(And (Eq z (binder lam (p 5)(p 6)))
 (And (Eq d (script lam (p 3)(p 4)))(And (shift Q a (p 0))(And (row Q n k a A (p 1)(p 3)(p 5))(row Q (Succ n)(Succ k)(p 0) B (p 2)(p 4)(p 6)))))).
Lemma fields_ren Q lam n k a A B x d z p f:rename_formula f (fields Q lam n k a A B x d z p)=fields (rename_parameters f Q) lam (rn f n)(rn f k)(rn f a)(rn f A)(rn f B)(rn f x)(rn f d)(rn f z)(act f p).
Proof. unfold fields,binder;cbn [rename_formula];rewrite !ArithmeticCapturedBinderRows.row_ren,fact_rename,!ArithmeticBinaryConstructors.binary_rename;destruct lam;unfold script,ArithmeticCapturedBinderRead.inner;rewrite ?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition one G Q lam n k a b A B x h z X (M:derives G (conditions Q))(E:derives G (Eq b(binder lam A B)))(R:derives G (row Q n k a b x h z))
 (use:forall J f p,move G J f->derives J (fields (rename_parameters f Q) lam (rn f n)(rn f k)(rn f a)(rn f A)(rn f B)(rn f x)(rn f h)(rn f z) p)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticCapturedBinderRows.project G Q lam n k a b A B x h z X M E R).
 intros J g lift ar br da db U V m sx sz sh sl left right;pose (p:=fun ii=>nth ii [lift;ar;br;da;db;U;V] Zero);eapply (use J g p m).
 unfold fields,p;cbn [nth];repeat first [assumption|apply and_intro].
Qed.
Definition same G Q n k a A x y d e U V (M:derives G (conditions Q))(L:derives G (row Q n k a A x d U))(R:derives G (row Q n k a A y e V)):
 derives G (And (Eq x y)(Eq U V)).
Proof.
 pose proof (ArithmeticSubstitutionFunctionality.substitution_unique _ _ _ _ _ _ _ _ (original_model _ _ M) (and_left _ _ _ L)(and_left _ _ _ R)) as eq.
 apply and_intro;[exact eq|];eapply (ArithmeticTypedSourcePackets.unique G Q n y d e U V M);[eapply ArithmeticFactTransport.transport;[|eapply and_right;exact L];eqs|eapply and_right;exact R].
Qed.
Definition agreement (p q:nat->term):=And (Eq (p 0)(q 0))(And (Eq (p 1)(q 1))(Eq (p 5)(q 5))).
Definition pair Q n k a A B C x h u y j z p q:=And (fields Q true n k a A B x h u p)(And (fields Q false n k a A C y j z q)(agreement p q)).
Lemma pair_ren Q n k a A B C x h u y j z p q f:rename_formula f (pair Q n k a A B C x h u y j z p q)=
 pair (rename_parameters f Q)(rn f n)(rn f k)(rn f a)(rn f A)(rn f B)(rn f C)(rn f x)(rn f h)(rn f u)(rn f y)(rn f j)(rn f z)(act f p)(act f q).
Proof. unfold pair,agreement;cbn [rename_formula];rewrite !fields_ren;reflexivity. Qed.
Definition aligned G Q n k a A B C x h u y j z p q (M:derives G (conditions Q))
 (L:derives G (fields Q true n k a A B x h u p))(R:derives G (fields Q false n k a A C y j z q)):derives G (pair Q n k a A B C x h u y j z p q).
Proof. apply and_intro;[exact L|apply and_intro;[exact R|apply and_intro]].
 - eapply (ArithmeticShiftFunctionality.shift_unique G _ _ Zero a);[exact (original_model _ _ M)|get L|get R].
 - eapply (same G Q n k a A _ _ (p 3)(q 3));[exact M|get L|get R].
Qed.
Theorem project G Q n k a t T A B C x h u y j z X (M:derives G (conditions Q))(E:derives G (Eq t(binder true A B)))(K:derives G (Eq T(binder false A C)))
 (L:derives G (row Q n k a t x h u))(R:derives G (row Q n k a T y j z))
 (use:forall J f p q,move G J f->derives J (pair (rename_parameters f Q)(rn f n)(rn f k)(rn f a)(rn f A)(rn f B)(rn f C)(rn f x)(rn f h)(rn f u)(rn f y)(rn f j)(rn f z) p q)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (one G Q true n k a t A B x h u X M E L).
 intros J f p m left;pose proof (m _ M) as mq;rewrite conditions_rename in mq;pose proof (m _ K) as eq;cbn [rename_formula] in eq;unfold binder in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose proof (m _ R) as rr;rewrite ArithmeticCapturedBinderRows.row_ren in rr.
 eapply (one J (rename_parameters f Q) false (rn f n)(rn f k)(rn f a)(rn f T)(rn f A)(rn f C)(rn f y)(rn f j)(rn f z) _ mq eq rr).
 intros Z g q mg right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (mg _ left) as lhs;rewrite fields_ren,ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in lhs;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in right.
 pose proof (mg _ mq) as M2;rewrite conditions_rename,ArithmeticCapturedBetaEndpoint.model_comp in M2.
 eapply (use Z (fun i=>g(f i))(act g p) q (join _ _ _ _ _ m mg));eapply aligned;[exact M2|exact lhs|exact right].
Qed.
End ArithmeticCapturedPairedBinders.
Print Assumptions ArithmeticCapturedPairedBinders.project.
