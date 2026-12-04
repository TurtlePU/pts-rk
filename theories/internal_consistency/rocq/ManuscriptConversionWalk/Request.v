(** The economic clocks at positions 16--18 are independent of the two
    service clocks in the physical deletion request. *)
From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock
 ArithmeticParallelPassObservation ArithmeticTermTowerBounds ArithmeticFiniteSetActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptDeletionWalk Require Invariant.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachInduction Require State.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedPrice Require Shell.
From ManuscriptRetainedRoot Require Coordinates.
From ManuscriptRetainedWalk Require Schema.
From ManuscriptApplicationPrice Require Clocks.
From ManuscriptConversionPrice Require Reserve.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value.
Local Abbreviation assign:=ArithmeticFusedSymbolicVectorClock.assignment.
Local Abbreviation act f:=(mapped(rn f)).

Definition point (p x w:env)d h r:=Imp(And(Coordinates.service p x w)(And(Schema.fees p x w d h)(Reserve.extra w r d h)))
 (Step.selected p x w d h).
Definition body:=point(fun i=>Var(26+i))(fun i=>Var(19+i))Var(Var 16)(Var 17)(Var 18).
Definition schema:=ArithmeticFusedSymbolicVectorClock.row 18(Var 32)body Var Zero.
Definition goal p x:=val 7 schema p x.
Lemma point_sub p x w d h r f:subst_formula f(point p x w d h r)=point
 (mapped(subst_term f)p)(mapped(subst_term f)x)(mapped(subst_term f)w)(subst_term f d)(subst_term f h)(subst_term f r).
Proof.
 unfold point,Coordinates.service,Invariant.inputs;cbn [subst_formula].
 rewrite Request.test_sub,Invariant.request_sub,Schema.selected_sub,Reserve.extra_sub.
 unfold Invariant.credit,Schema.fees;cbn [subst_formula];rewrite ArithmeticTermTowerBounds.iterate_subst;reflexivity.
Qed.
Lemma literal p x w:val 19 body(assign 7 p x)w=point p x w(w 16)(w 17)(w 18).
Proof.
 unfold val,body;rewrite point_sub. unfold point.
 apply(f_equal2 Imp);[|reflexivity].
 apply(f_equal2 And);[|reflexivity];unfold Coordinates.service;apply(f_equal2 And);[reflexivity|].
 apply Request.test_ext.
 - intro i;change(assign 19(assign 7 p x)w(26+i)=p i).
   unfold assign;replace (26+i <? 19) with false by(symmetry;apply Nat.ltb_ge;lia).
   replace (26+i-19 <? 7) with false by(symmetry;apply Nat.ltb_ge;lia).
   replace (26+i-19-7) with i by lia;reflexivity.
 - intros i hi;change(assign 19(assign 7 p x)w(19+i)=x i).
   unfold assign;replace (19+i <? 19) with false by(symmetry;apply Nat.ltb_ge;lia).
   replace (19+i-19) with i by lia;rewrite(proj2(Nat.ltb_lt i 7)hi);reflexivity.
 - intros i hi;change(assign 19(assign 7 p x)w i=w i).
   unfold assign at 1;rewrite(proj2(Nat.ltb_lt i 19)ltac:(lia));reflexivity.
Qed.
Lemma small:bounded schema.
Proof.
 apply ArithmeticFusedSymbolicVectorClock.bounded_row,bounded_imp;[|apply Step.bounded_selected].
 apply bounded_and.
 - apply bounded_and.
   + match goal with |- bounded(Invariant.inputs ?p ?x ?w)=>
       pose proof(ArithmeticFiniteSetActions.substitution_bounded _ Request.ordinary_bounded (assign 16(assign 7 p x)w))as bp;
       change(bounded(val 16 Invariant.body(assign 7 p x)w))in bp;rewrite Invariant.literal in bp;
       inversion bp;assumption end.
   + apply ArithmeticFiniteSetActions.substitution_bounded,ManuscriptReachInduction.State.small.
 - apply bounded_and;[|apply Reserve.bounded_extra].
   unfold Schema.fees,Shell.child_caps;repeat first[apply bounded_le|apply bounded_and].
Qed.
Definition vector(w:env)d h r i:=match i with 16=>d|17=>h|18=>r|_=>w i end.
Lemma for_vector p x w d h r:point p x(vector w d h r)d h r=point p x w d h r.
Proof.
 unfold point;apply(f_equal2 Imp);[|reflexivity].
 apply(f_equal2 And);[|reflexivity];unfold Coordinates.service;apply(f_equal2 And);[reflexivity|].
 apply Request.test_ext;try reflexivity.
 intros i hi;unfold vector;do 16(destruct i;[reflexivity|]);lia.
Qed.
Lemma as_row p x:goal p x=ArithmeticFusedSymbolicVectorClock.row 18(p 25)body(assign 7 p x)Zero.
Proof. unfold goal,schema,val;rewrite ArithmeticFusedSymbolicVectorClock.row_sub;reflexivity. Qed.
Lemma invoke G p x w d h r (all:derives G(goal p x))(zero:derives G(Eq(w 0)Zero))
 (fits:forall i,i<16->derives G(Le(w i)(p 25)))(space:derives G(Le(p 21)(p 25)))
 (live:derives G(Coordinates.service p x w))
 (pr:Step.prices G p x w d h)(extra:derives G(Reserve.extra w r d h)):derives G(Step.selected p x w d h).
Proof.
 destruct(Schema.reserve _ _ _ _ _ _ pr space)as [pd ph].
 pose(standard:=Reserve.application _ _ _ _ _ extra).
 pose(pr0:=transitive _ _ _ _ (Double.operand G r _)(transitive _ _ _ _(and_right _ _ _ standard)pd)).
 assert(fits':forall i,i<19->derives G(Le(vector w d h r i)(p 25))).
 { intros i hi;destruct(lt_dec i 16);[assert(v:vector w d h r i=w i)by(unfold vector;do 16(destruct i;[reflexivity|]);lia);rewrite v;apply fits,l|].
   destruct(Nat.eq_dec i 16);[subst;exact pd|]. destruct(Nat.eq_dec i 17);[subst;exact ph|assert(i=18)by lia;subst;exact pr0]. }
 rewrite as_row in all;pose proof(ArithmeticFusedSymbolicVectorClock.use _ 18 _ _ _ _ (vector w d h r)all zero fits')as row.
 rewrite literal in row;change(derives G(point p x(vector w d h r)d h r))in row;rewrite for_vector in row.
 exact(imp_elim _ _ _ row(and_intro _ _ _ live(and_intro _ _ _(Schema.pack_prices _ _ _ _ _ _ pr)extra))).
Qed.
Lemma pack G p x (use:forall J f(w:env),moves G J f->
 (forall i,i<16->derives J(Le(w i)(rn f(p 25))))->derives J(Eq(w 0)Zero)->
 derives J(Coordinates.service(act f p)(act f x)w)->
 Step.prices J(act f p)(act f x)w(w 16)(w 17)->derives J(Reserve.extra w(w 18)(w 16)(w 17))->
 derives J(Step.selected(act f p)(act f x)w(w 16)(w 17))):derives G(goal p x).
Proof.
 rewrite as_row;apply ArithmeticFusedSymbolicVectorClock.intro;intros J f w mv fit zero.
 rewrite <-(ArithmeticFusedSymbolicVectorClock.value_ext 19 body(assign 7(act f p)(act f x))w _ w).
 - rewrite literal;apply imp_intro.
   match goal with |-derives (?A :: ?I) _=>pose(row:=here I A)end.
   pose(both:=and_right _ _ _ row).
   eapply(use _ f w);[intros F H;apply under,mv,H|intros;apply under,fit;lia|apply under,zero|
    exact(and_left _ _ _ row)|
    apply Schema.unpack_prices;exact(and_left _ _ _ both)|exact(and_right _ _ _ both)].
 - intro i;unfold assign,ArithmeticParallelPassObservation.ren;destruct(Nat.ltb i 7);reflexivity.
 - reflexivity.
Qed.
Print Assumptions invoke.
Print Assumptions pack.
