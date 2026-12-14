(** Stop a bounded descent at any named physical digit. The same adjacent
    pass rule is used for the endpoint and for every interior position. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticMaximumFunctionality ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedOccurrenceInduction ArithmeticRankedHistoryDescent
 ArithmeticSourceModelWitnesses.
Module ArithmeticRankedHistoryAtDigit.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticRankedOccurrenceInduction.ArithmeticRankedOccurrenceInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation sub:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation cur:=ArithmeticRankedHistoryDescent.current.
Local Abbreviation digit:=ArithmeticRankedHistoryDescent.digit. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Definition fields (p:fs) (j z:term) (i:nat):=match i with 0|1|2|3|4|5=>p i|6=>j|7=>z|S(S(S(S(S(S(S(S k)))))))=>p k end.
Definition inner (p:fs) (k:nat):=p (8+k).
Definition choice A (p:fs) i t:=Or (cur A (inner p)(p 6)(p 7))(And(Le(Succ(p 6))i)(cur A (inner p)i t)).
Definition selected (A:motive):motive.
Proof.
 refine (Motive (fun p i _ t _ _ _=>choice A p i t) _ _ _ _).
 - intros;unfold choice,cur;apply bounded_or;[apply test_bounded|apply bounded_and;[constructor|apply test_bounded]].
 - intros;unfold choice;rewrite (H 6),(H 7);f_equal;[|f_equal];apply ArithmeticRankedHistoryDescent.current_ext;intro k;apply H.
 - intros;unfold choice;cbn [rename_formula];rewrite !ArithmeticRankedHistoryDescent.current_ren;reflexivity.
 - intros;unfold choice;cbn [subst_formula];rewrite !ArithmeticRankedHistoryDescent.current_sub;reflexivity.
Defined.
Definition index G A p i j t (e:derives G(Eq i j))(a:derives G(cur A p i t)):derives G(cur A p j t).
Proof.
 pose proof(eq_subst G i j (cur A (ren S p)(Var 0)(shift_term t))) as law;unfold inst in law;rewrite !ArithmeticRankedHistoryDescent.current_sub,!ArithmeticEquality.instantiate_shift_term in law.
 rewrite (ArithmeticRankedHistoryDescent.current_ext A _ p _ _ (fun k=>ArithmeticEquality.instantiate_shift_term i(p k))),
 (ArithmeticRankedHistoryDescent.current_ext A _ p _ _ (fun k=>ArithmeticEquality.instantiate_shift_term j(p k))) in law;exact(law e a).
Defined.
Definition stop G A (p:fs) j z i t (le:derives G(Le j i))(dz:derives G(digit p j z))(dt:derives G(digit p i t))(a:derives G(cur A p i t)):
 derives G(choice A (fields p j z)i t).
Proof.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare G i j)| |apply or_right,and_intro;[apply here|apply under;exact a]].
 apply or_left;pose(ij:=ArithmeticMaximumFunctionality.antisymmetric _ i j (here _ _)(under _ _ _ le)).
 pose(d1:=ArithmeticNormalHistoryTraversal.digit_index _ _ _ _ _ _ ij (under _ _ _ dt)).
 pose(same:=ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ d1 (under _ _ _ dz)).
 eapply ArithmeticRankedHistoryDescent.change;[exact same|eapply index;[exact ij|apply under;exact a]].
Defined.
Theorem at_digit G A (p:fs) t j z (rule:ArithmeticRankedHistoryDescent.rule G A p)
 (h:derives G(hist (p 0)(p 1)(p 2)t(p 5)(p 4)(p 3)))(start:derives G(cur A p (p 4)t))
 (within:derives G(Le j(p 4)))(named:derives G(digit p j z)):derives G(cur A p j z).
Proof.
 pose(s:=fields p j z).
 assert(advance:ArithmeticRankedHistoryDescent.rule G (selected A)s).
 { intros J f m i x y hi dx dy edge old.
   change (derives J(choice A (fields (ren f p)(rn f j)(rn f z))(Succ i)x)) in old.
   change (derives J(choice A (fields (ren f p)(rn f j)(rn f z))i y)).
   eapply or_elim;[exact old|apply or_left,here|].
   pose proof(m _ named) as nz;unfold digit in nz;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in nz.
   eapply(stop _ A (ren f p));[apply ArithmeticDiscreteOrder.reflects;eapply and_left;apply here|apply under;exact nz|apply under;exact dy|].
   eapply (rule _ f);[intros F a;apply under,m,a|apply under;exact hi|apply under;exact dx|apply under;exact dy|apply under;exact edge|eapply and_right;apply here]. }
 pose(begin0:=stop G A p j z (p 4)t within named (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ h)start).
 pose(out:=ArithmeticRankedHistoryDescent.descend G (selected A)s t advance h begin0);eapply or_elim;[exact out|apply here|apply false_elim].
 assert(no:derives _ (Eq(Succ j)Zero)) by(eapply forward;[apply arithmetic,order_zero|eapply and_left;apply here]).
 eapply imp_elim;[apply arithmetic,successor_nonzero|exact no].
Qed.
End ArithmeticRankedHistoryAtDigit.
Print Assumptions ArithmeticRankedHistoryAtDigit.at_digit.
