(** Follow a ranked classifier for the paid prefix of a longer physical
    history. Digit j has exactly d passes before it when length = j+d.
    The proof works on the stored digits and never allocates a subhistory. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments ArithmeticLocalAssignments ArithmeticDigitSubstitution
 ArithmeticRankedOccurrenceInduction ArithmeticRankedHistoryDescent ArithmeticRankedHistoryAtDigit ArithmeticUniformHistoryStamp ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticWorkerBodyParallelProgram ArithmeticNormalHistorySyntax
 ArithmeticBoundedDigits ArithmeticParallelPassObservation ArithmeticCallBounds.
Module ArithmeticDevelopedPrefixClock.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation sub:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation live:=ArithmeticUniformHistoryStamp.live. Local Abbreviation fs:=(nat->term).
Local Abbreviation cur:=ArithmeticRankedHistoryDescent.current. Local Abbreviation digit:=ArithmeticRankedHistoryDescent.digit.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation pay:=ArithmeticUniformSweepSite.supplied.
Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed. Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Definition point A (p:fs) j i n t g d:=Imp(Eq i(Add j d))(live A p d n t g).
Definition gate A (p:fs) cap j i n t g:=ArithmeticBoundedQuantifierBlocks.alls 1 cap(point A(ren S p)(shift_term j)(shift_term i)(shift_term n)(shift_term t)(shift_term g)(Var 0)).
Lemma point_ext A p q j i n t g d (E:forall k,p k=q k):point A p j i n t g d=point A q j i n t g d.
Proof. unfold point;rewrite(ArithmeticUniformHistoryStamp.live_ext A p q _ _ _ _ E);reflexivity. Qed.
Lemma point_ren A p j i n t g d f:rename_formula f(point A p j i n t g d)=point A(ren f p)(rn f j)(rn f i)(rn f n)(rn f t)(rn f g)(rn f d).
Proof. unfold point;cbn [rename_formula rename_term];rewrite ArithmeticUniformHistoryStamp.live_ren;reflexivity. Qed.
Lemma point_sub A p j i n t g d f:subst_formula f(point A p j i n t g d)=point A(sub f p)(st f j)(st f i)(st f n)(st f t)(st f g)(st f d).
Proof. unfold point;cbn [subst_formula subst_term];rewrite ArithmeticUniformHistoryStamp.live_sub;reflexivity. Qed.
Lemma gate_ext A p q cap j i n t g (E:forall k,p k=q k):gate A p cap j i n t g=gate A q cap j i n t g.
Proof. unfold gate;f_equal;apply point_ext;intro k;unfold ren;rewrite E;reflexivity. Qed.
Lemma gate_ren A p cap j i n t g f:rename_formula f(gate A p cap j i n t g)=gate A(ren f p)(rn f cap)(rn f j)(rn f i)(rn f n)(rn f t)(rn f g).
Proof. unfold gate;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!ArithmeticFormulaActions.rename_shift;f_equal;apply point_ext;intro k;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma gate_sub A p cap j i n t g f:subst_formula f(gate A p cap j i n t g)=gate A(sub f p)(st f cap)(st f j)(st f i)(st f n)(st f t)(st f g).
Proof. unfold gate;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticDigitSubstitution.lift_shift;f_equal;apply point_ext;intro k;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Definition tail (p:fs) k:=p(9+k).
Definition motive A:=ArithmeticRankedOccurrenceInduction.Motive (fun p i n t _ g _=>gate A(tail p)(p 7)(p 6)i n t g)
 (fun p i n t _ g _=>ltac:(unfold gate,point;apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply bounded_eq|apply ArithmeticUniformHistoryStamp.live_bounded]))
 (fun p q i n t _ g _ e=>ltac:(change (gate A(tail p)(p 7)(p 6)i n t g=gate A(tail q)(q 7)(q 6)i n t g);rewrite(e 6),(e 7);apply gate_ext;intro k;exact(e(9+k))))
 (fun p i n t _ g _ f=>gate_ren A(tail p)(p 7)(p 6)i n t g f)
 (fun p i n t _ g _ f=>gate_sub A(tail p)(p 7)(p 6)i n t g f).
Definition apply_gate G A p cap j i n t g d (h:derives G(gate A p cap j i n t g))(bound:derives G(Le d cap))(eq:derives G(Eq i(Add j d))):derives G(live A p d n t g).
Proof.
 pose(a:=fun _:nat=>d). pose proof(ArithmeticUniversalBlocks.assigned 1 G cap _ a (fun _ _=>bound)h)as v.
 rewrite point_sub in v;unfold shift_term in v;change (derives G(point A(sub(ArithmeticLocalAssignments.assign 1 a)(ren S p))
 (st(ArithmeticLocalAssignments.assign 1 a)(up 1 j))(st(ArithmeticLocalAssignments.assign 1 a)(up 1 i))(st(ArithmeticLocalAssignments.assign 1 a)(up 1 n))
 (st(ArithmeticLocalAssignments.assign 1 a)(up 1 t))(st(ArithmeticLocalAssignments.assign 1 a)(up 1 g))d)) in v.
 rewrite !ArithmeticLocalAssignments.assign_up,(point_ext A _ p _ _ _ _ _ _ (fun k=>ArithmeticLocalAssignments.assign_up 1 a(p k)))in v;exact(imp_elim _ _ _ v eq).
Qed.
Definition introduce G A p cap j i n t g (use:forall K f d,mv G K f->derives K(Le d(rn f cap))->derives K(Eq(rn f i)(Add(rn f j)d))->derives K(live A(ren f p)d(rn f n)(rn f t)(rn f g))):derives G(gate A p cap j i n t g).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply(use _ S(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia|apply here].
Qed.
Definition change_grade G A p d e n t g (eq:derives G(Eq d e))(v:derives G(live A p d n t g)):derives G(live A p e n t g).
Proof.
 pose proof(eq_subst G d e(live A(ren S p)(Var 0)(shift_term n)(shift_term t)(shift_term g)))as law;unfold inst in law;rewrite !ArithmeticUniformHistoryStamp.live_sub,!instantiate_shift_term in law.
 rewrite (ArithmeticUniformHistoryStamp.live_ext A _ p _ _ _ _ (fun k=>instantiate_shift_term d(p k))),
 (ArithmeticUniformHistoryStamp.live_ext A _ p _ _ _ _ (fun k=>instantiate_shift_term e(p k)))in law;exact(law eq v).
Qed.
Definition successor_room G j cap i d (earlier:derives G(Le(Succ i)(Add j cap)))(position:derives G(Eq i(Add j d))):derives G(Le(Succ d)cap).
Proof.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare G cap d)| |apply here]. apply false_elim.
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply transitive;[apply under;exact earlier|eapply right_equality;[apply symmetry;apply under;exact position|apply ArithmeticAdditionOrder.right_monotone,here]].
Qed.
Definition coordinates (q:fs) n H len end0 j cap g (p:fs) i:=match i with
 |0=>q 0|1=>q 5|2=>n|3=>H|4=>len|5=>end0|6=>j|7=>cap|8=>g|S(S(S(S(S(S(S(S(S k))))))))=>p k end.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Theorem at_digit G A p q n t end0 len H g j cap i z r (law:rules A)(supplied:derives G(pay p q cap))(enable:derives G(allowed A p q))
 (h:derives G(hist(q 0)(q 5)n t end0 len H))(start:derives G(live A p cap n t g))(clock:derives G(Eq len(Add j cap)))
 (idx:derives G(Le i len))(fetch:derives G(ArithmeticBoundedDigits.digitF H(Succ(q 0))i z))(position:derives G(Eq i(Add j r)))(left:derives G(Le r cap)):derives G(live A p r n z g).
Proof.
 pose(e:=coordinates q n H len end0 j cap g p).
 assert(step:ArithmeticRankedHistoryDescent.rule G(motive A)e).
 { intros J f m k x y earlier _ _ edge prev. eapply(introduce J A(ren f p)(rn f cap)(rn f j)k(rn f n)y(rn f g)).
   intros K l d more b at0. pose(mg:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
   pose proof(more _ earlier)as e0;cbn [rename_formula rename_term]in e0.
   pose proof(more _ (m _ clock))as total;cbn [rename_formula rename_term]in total.
   assert(cap0:derives K(Le(Succ d)(rn l(rn f cap))))by (eapply successor_room;[eapply right_equality;[exact total|exact e0]|exact at0]).
   assert(pos:derives K(Eq(Succ(rn l k))(Add(rn l(rn f j))(Succ d)))) by (eapply transitivity;[apply successor;exact at0|apply symmetry;apply arithmetic,addition_successor]).
   change(derives J(gate A(ren f p)(rn f cap)(rn f j)(Succ k)(rn f n)x(rn f g)))in prev.
   pose proof(more _ prev)as old;rewrite gate_ren in old.
   pose(v:=apply_gate K A _ _ _ _ _ _ _ (Succ d)old cap0 pos).
   eapply(ArithmeticUniformHistoryStamp.advance K A(ren l(ren f p))(ren l(ren f q))d _ _ _ _ law);[|pose proof(more _ (m _ enable))as a;rewrite !ArithmeticUniformSweepSite.allowed_ren in a;exact a|exact v|apply or_right;lift more edge ArithmeticWorkerBodyParallelProgram.pass_rename].
   pose proof(more _ (m _ supplied))as s;rewrite !ArithmeticUniformSweepSite.supplied_ren in s.
   apply and_intro;[exact(and_left _ _ _ s)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ s))|apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ s)))]]].
   eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact cap0|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ s)))]. }
 assert(initial:derives G(cur(motive A)e len t)).
 { eapply(introduce G A p cap j len n t g);intros J f d m bd eq. eapply change_grade;[eapply (ArithmeticAdditionCancellation.cancel_left J (rn f cap)d(rn f j));eapply transitivity;[apply symmetry;exact(m _ clock)|exact eq]|lift m start ArithmeticUniformHistoryStamp.live_ren]. }
 exact(apply_gate G A p cap j i n z g r(ArithmeticRankedHistoryAtDigit.at_digit G(motive A)e t i z step h initial idx fetch)left position).
Qed.
End ArithmeticDevelopedPrefixClock.
Print Assumptions ArithmeticDevelopedPrefixClock.at_digit.
