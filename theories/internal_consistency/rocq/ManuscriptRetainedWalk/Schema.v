(** w0..15 remain the literal deletion request. The last two coordinates
    are independent prices for the active operand and the old proof. *)
From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock
 ArithmeticParallelPassObservation ArithmeticTermTowerBounds ArithmeticDigitSubstitution ArithmeticMultiplicationLaws ArithmeticProductComparison
 ArithmeticEquality ArithmeticFiniteSetActions ArithmeticNumeralDeductions ArithmeticDigitBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptDeletionWalk Require Invariant.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachInduction Require State.
From ManuscriptOperandWalk Require WalkGoal.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptRetainedBudget Require Budget.
From ManuscriptRetainedPrice Require Shell.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedRoot Require Coordinates.
From ManuscriptRetainedWalk Require Access.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value.
Local Abbreviation assign:=ArithmeticFusedSymbolicVectorClock.assignment.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation Q:=Double.ceiling.
Definition fees(p x w:env)d h:=And(Shell.child_caps w(Q d)(Q d)(Q d))
 (And(Le(w 9)(Q d))(And(Le(x 0)(Q h))(And(Le(Q(Budget.height d h))(p 21))(Le(Q(Budget.height d h))(p 22))))).
Definition point D(p x w:env)d h:=Imp(And(Access.good D p(x 0))(And(Coordinates.service p x w)(fees p x w d h)))
 (Step.selected p x w d h).
Definition body D:=point D(fun i=>Var(25+i))(fun i=>Var(18+i))Var(Var 16)(Var 17).
Definition schema D:=ArithmeticFusedSymbolicVectorClock.row 17(Var 32)(body D)Var Zero.
Definition goal D p x:=val 7(schema D)p x.
Lemma selected_sub p x w d h f:subst_formula f(Step.selected p x w d h)=
 Step.selected(mapped(subst_term f)p)(mapped(subst_term f)x)(mapped(subst_term f)w)(subst_term f d)(subst_term f h).
Proof. unfold Step.selected,BEx,Step.pair;cbn [subst_formula];rewrite WalkGoal.pair_sub.
 unfold mapped;rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma point_sub D p x w d h f:subst_formula f(point D p x w d h)=
 point D(mapped(subst_term f)p)(mapped(subst_term f)x)(mapped(subst_term f)w)(subst_term f d)(subst_term f h).
Proof.
 unfold point,Coordinates.service,Invariant.inputs;cbn [subst_formula].
 rewrite Access.good_sub,Request.test_sub,Invariant.request_sub,selected_sub.
 unfold Invariant.credit;cbn [subst_formula];rewrite ArithmeticTermTowerBounds.iterate_subst;reflexivity.
Qed.
Lemma literal D p x w:val 18(body D)(assign 7 p x)w=point D p x w(w 16)(w 17).
Proof.
 unfold val,body;rewrite point_sub. unfold point.
 apply (f_equal2 Imp);[|reflexivity]. apply (f_equal2 And).
 - apply ArithmeticFusedSymbolicVectorClock.value_ext;[|reflexivity].
   intro i;change(assign 18(assign 7 p x)w(25+i)=p i).
   unfold assign;replace (25+i <? 18) with false by(symmetry;apply Nat.ltb_ge;lia).
   replace (25+i-18 <? 7) with false by(symmetry;apply Nat.ltb_ge;lia).
   replace (25+i-18-7) with i by lia;reflexivity.
 - apply (f_equal2 And);[|reflexivity]. unfold Coordinates.service;apply (f_equal2 And);[reflexivity|].
   apply Request.test_ext.
   + intro i;change(assign 18(assign 7 p x)w(25+i)=p i).
     unfold assign;replace (25+i <? 18) with false by(symmetry;apply Nat.ltb_ge;lia).
     replace (25+i-18 <? 7) with false by(symmetry;apply Nat.ltb_ge;lia).
     replace (25+i-18-7) with i by lia;reflexivity.
   + intros i hi;change(assign 18(assign 7 p x)w(18+i)=x i).
     unfold assign;replace (18+i <? 18) with false by(symmetry;apply Nat.ltb_ge;lia).
     replace (18+i-18) with i by lia;rewrite(proj2(Nat.ltb_lt i 7)hi);reflexivity.
   + intros i hi;change(assign 18(assign 7 p x)w i=w i).
     unfold assign at 1;rewrite(proj2(Nat.ltb_lt i 18)ltac:(lia));reflexivity.
Qed.
Lemma small D (b:bounded D):bounded(schema D).
Proof.
 apply ArithmeticFusedSymbolicVectorClock.bounded_row,bounded_imp;[|apply Step.bounded_selected].
 apply bounded_and;[apply ArithmeticFiniteSetActions.substitution_bounded,b|].
 apply bounded_and.
 - apply bounded_and.
   + match goal with |- bounded(Invariant.inputs ?p ?x ?w)=>
       pose proof(ArithmeticFiniteSetActions.substitution_bounded _ Request.ordinary_bounded (assign 16(assign 7 p x)w))as bp;
       change(bounded(val 16 Invariant.body(assign 7 p x)w))in bp;rewrite Invariant.literal in bp;
       inversion bp;assumption end.
   + apply ArithmeticFiniteSetActions.substitution_bounded,ManuscriptReachInduction.State.small.
 - unfold fees,Shell.child_caps;repeat first[apply bounded_le|apply bounded_and].
Qed.
Lemma unpack_prices G p x w d h (paid:derives G(fees p x w d h)):Step.prices G p x w d h.
Proof.
 pose(rest:=and_right _ _ _ paid). pose(tail:=and_right _ _ _ rest). pose(room:=and_right _ _ _ tail).
 exact(Step.Prices _ _ _ _ _ _ (and_left _ _ _ paid)(and_left _ _ _ rest)(and_left _ _ _ tail)
   (and_left _ _ _ room)(and_right _ _ _ room)).
Qed.
Lemma pack_prices G p x w d h (paid:Step.prices G p x w d h):derives G(fees p x w d h).
Proof. destruct paid. unfold fees. repeat first[assumption|apply and_intro]. Qed.
Definition vector(w:env)d h i:=match i with 16=>d|17=>h|_=>w i end.
Lemma for_vector D p x w d h:
 point D p x(vector w d h)d h=point D p x w d h.
Proof.
 unfold point;apply(f_equal2 Imp);[|reflexivity];apply(f_equal2 And);[reflexivity|].
 apply(f_equal2 And);[|reflexivity];unfold Coordinates.service;apply(f_equal2 And);[reflexivity|].
 apply Request.test_ext;try reflexivity.
 intros i hi;unfold vector;do 16(destruct i;[reflexivity|]);lia.
Qed.
Lemma reserve G p x w d h (price:Step.prices G p x w d h)(space:derives G(Le(p 21)(p 25))):
 (derives G(Le d(p 25))*derives G(Le h(p 25)))%type.
Proof.
 pose(fit:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 2 G(Budget.height d h))
   (transitive _ _ _ _ (Step.workspace price)space)).
 split;[exact(transitive _ _ _ _ (Budget.allowance G d h)fit)|].
 eapply transitive;[|exact fit]. unfold Budget.height.
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply left_equality;[eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]|].
 apply ArithmeticProductComparison.left_monotone;exact(ArithmeticNumeralDeductions.order 64 1 ltac:(lia) G).
Qed.
Lemma as_row D p x:goal D p x=ArithmeticFusedSymbolicVectorClock.row 17(p 25)(body D)(assign 7 p x)Zero.
Proof. unfold goal,schema,val;rewrite ArithmeticFusedSymbolicVectorClock.row_sub;reflexivity. Qed.
Lemma invoke D G p x w d h (all:derives G(goal D p x))(zero:derives G(Eq(w 0)Zero))
 (fits:forall i,i<16->derives G(Le(w i)(p 25)))(space:derives G(Le(p 21)(p 25)))
 (good:derives G(Access.good D p(x 0)))(live:derives G(Coordinates.service p x w))(pr:Step.prices G p x w d h):
 derives G(Step.selected p x w d h).
Proof.
 destruct(reserve _ _ _ _ _ _ pr space)as [pd ph].
 assert(fits':forall i,i<18->derives G(Le(vector w d h i)(p 25))).
 { intros i hi;destruct(lt_dec i 16);[assert(v:vector w d h i=w i)by(unfold vector;do 16(destruct i;[reflexivity|]);lia);rewrite v;apply fits,l|].
   destruct(Nat.eq_dec i 16);[subst;exact pd|assert(i=17)by lia;subst;exact ph]. }
 rewrite as_row in all;pose proof(ArithmeticFusedSymbolicVectorClock.use _ 17 _ _ _ _ (vector w d h)all zero fits')as H.
 rewrite literal in H;change(derives G(point D p x(vector w d h)d h))in H;rewrite for_vector in H.
 exact(imp_elim _ _ _ H(and_intro _ _ _ good(and_intro _ _ _ live(pack_prices _ _ _ _ _ _ pr)))).
Qed.
Lemma pack D G p x (use:forall J f(w:env),moves G J f->
 (forall i,i<16->derives J(Le(w i)(rn f(p 25))))->derives J(Eq(w 0)Zero)->
 derives J(Access.good D(act f p)(rn f(x 0)))->derives J(Coordinates.service(act f p)(act f x)w)->
 Step.prices J(act f p)(act f x)w(w 16)(w 17)->derives J(Step.selected(act f p)(act f x)w(w 16)(w 17))):
 derives G(goal D p x).
Proof.
 rewrite as_row;apply ArithmeticFusedSymbolicVectorClock.intro;intros J f w mv fit zero.
 rewrite <-(ArithmeticFusedSymbolicVectorClock.value_ext 18(body D)(assign 7(act f p)(act f x))w _ w).
 - rewrite literal;apply imp_intro.
   match goal with |-derives (?A :: ?I) _=>pose(r:=here I A)end.
   eapply(use _ f w);[intros F H;apply under,mv,H|intros;apply under,fit;lia|apply under,zero|
    exact(and_left _ _ _ r)|exact(and_left _ _ _(and_right _ _ _ r))|apply unpack_prices;exact(and_right _ _ _(and_right _ _ _ r))].
 - intro i;unfold assign,ArithmeticParallelPassObservation.ren;destruct(Nat.ltb i 7);reflexivity.
 - reflexivity.
Qed.
Print Assumptions invoke.
Print Assumptions pack.
