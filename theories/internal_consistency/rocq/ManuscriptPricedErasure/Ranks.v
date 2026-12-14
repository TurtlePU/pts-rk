(** Fill an omitted intermediate binary numeral in a fresh original model.
    The resulting estimate concerns the two original physical rank codes. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticNaturalTotality ArithmeticNumericEnvelopes
 ArithmeticNaturalSuccessorBound ArithmeticModelCarrier ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticNaturalInjectivity ArithmeticEquality ArithmeticCallCongruence.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Double Nested.
From ManuscriptRoundPropagation Require Supply.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation val W R a i := (fact R(Succ W)Natural[a;i]).
Local Abbreviation moves := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation lead := ArithmeticNumericEnvelopes.head_limit.
Local Abbreviation var := (unary TVar).
Local Abbreviation Q := Double.ceiling.
Lemma steps_ren k t f:rn f(Storage.steps k t)=Storage.steps k(rn f t).
Proof. induction k;cbn [Storage.steps rename_term];congruence. Qed.
Lemma read G W R n Z (h:derives G(ArithmeticNaturalTotality.certificate W R n))
 (use:forall J f,moves G J f->forall a,derives J(val(rn f W)(rn f R)a(rn f n))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact h|];eapply(use _ S(ArithmeticSourceModelWitnesses.under_binder _ _)(Var 0)).
 eapply and_right;eapply and_right;apply here. Qed.
Lemma between G W R n a i b j Z (src:derives G(raw W R))(lo:derives G(val W R a i))(hi:derives G(val W R b j))
 (use:forall J f,moves G J f->forall U P x,derives J(raw U P)->derives J(val U P(rn f a)(rn f i))->
 derives J(val U P x(rn f n))->derives J(val U P(rn f b)(rn f j))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(U:=Add W(lead n));pose(w:=ArithmeticAdditionCancellation.extend_right G W(lead n)).
 pose(fee:=ArithmeticDigitBounds.extend_left G W(lead n)).
 eapply(Supply.open_one Supply.raw G U Zero Zero);intros J f m P _ dst.
 pose proof(m _ fee)as paid;cbn [rename_formula]in paid;rewrite ArithmeticNumericEnvelopes.head_limit_rename in paid.
 pose proof(m _ src)as old;rewrite model_rename in old.
 pose proof(m _ lo)as l;pose proof(m _ hi)as r;rewrite fact_rename in l,r.
 pose(l':=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ w)old dst l).
 pose(r':=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ w)old dst r);clearbody l' r'.
 eapply read;[exact(ArithmeticNaturalTotality.natural_total J (rn f U)P(rn f n)dst paid)|].
 intros I g v x number;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m v)(rn g(rn f U))(rn g P)x).
 - change(derives J(raw(rn f U)P))in dst;pose proof(v _ dst)as d;rewrite model_rename in d;exact d.
 - change(derives J(val(rn f U)P(rn f a)(rn f i)))in l'.
   pose proof(v _ l')as d;rewrite fact_rename in d;cbn [map]in d;
   rewrite (ArithmeticEquality.rename_term_comp a g f),(ArithmeticEquality.rename_term_comp i g f)in d;exact d.
 - rewrite (ArithmeticEquality.rename_term_comp n g f)in number;exact number.
 - change(derives J(val(rn f U)P(rn f b)(rn f j)))in r'.
   pose proof(v _ r')as d;rewrite fact_rename in d;cbn [map]in d;
   rewrite (ArithmeticEquality.rename_term_comp b g f),(ArithmeticEquality.rename_term_comp j g f)in d;exact d.
Qed.
Theorem advance k :forall G W R a i b h,derives G(raw W R)->derives G(val W R a i)->
 derives G(val W R b(Storage.steps k i))->derives G(Le(var a)(Q h))->derives G(Le(var b)(Q(Storage.steps k h))).
Proof.
 induction k as [|k ih];intros G W R a i b h M l r old.
 - pose(same:=ArithmeticNaturalInjectivity.natural_injective _ _ _ _ _ _ M l r).
   eapply left_equality;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact same]|exact old].
 - eapply(between G W R (Storage.steps k i)a i b (Storage.steps (S k)i) _ M l r).
   intros J f m U P x dst lo mid high;change(derives J(Le(rn f(var b))(Q(rn f(Storage.steps(S k)h)))));rewrite ArithmeticArgumentPruning.unary_rename,steps_ren.
   pose proof(m _ old)as base;cbn [rename_formula]in base;rewrite ArithmeticArgumentPruning.unary_rename in base.
   rewrite steps_ren in mid,high.
   apply(Nested.square _ (var x));[exact(ih _ _ _ _ _ _ _ dst lo mid base)|
    exact(ArithmeticNaturalSuccessorBound.bound _ _ _ _ _ _ dst mid high)].
Qed.
Print Assumptions advance.
