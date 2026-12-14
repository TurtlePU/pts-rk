(** Bounded induction on the original typing clock for hidden product
    formation. The context, replacement and observations can change at
    each earlier use, while all checker tables stay fixed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticFusedPathDeclarationProductSite ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticTypingOffsetParameters ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticClauseAssignments ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses
 ArithmeticTermTowerBounds ArithmeticFormulaActions ArithmeticTypingRowDescent ArithmeticGuardedPlateauDescent ArithmeticCallCongruence ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticAlignedLookupSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits.
Module ArithmeticFusedPathDeclarationProductClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module D:=ArithmeticFusedPathDeclarationProductSite.ArithmeticFusedPathDeclarationProductSite. Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation sub:=subst_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls. Local Abbreviation assign:=ArithmeticLocalAssignments.assign.
Local Abbreviation cap:=D.cap. Local Abbreviation test:=D.test. Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation ceiling:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Lemma test_ren Q K N F v r s g:rename_formula g(test Q K N F v r s)=test(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(O.rename_parameters g F)(rn g v)(ren g r)(ren g s).
Proof. unfold test;cbn [rename_formula];rewrite D.state_ren,D.result_ren;reflexivity. Qed.
Lemma ext Q K N F v r t s z (roots:forall i,i<4->r i=t i)(node:forall i,i<12->s i=z i):test Q K N F v r s=test Q K N F v t z.
Proof.
 unfold test,D.state,D.result;rewrite (ArithmeticFusedSymbolicOffsetEvidence.point_ext _ _ r t _ _ _ _ _ _ roots),(roots 0) by lia.
 rewrite(node 0),(node 1),(node 2),(node 3),(node 4),(node 5),(node 6),(node 7),(node 8),(node 9),(node 10),(node 11)by lia;reflexivity.
Qed.
Definition retime G Q i j x (eq:derives G(Eq i j))(old:derives G(ArithmeticTypingRowDescent.result false Q i x)):derives G(ArithmeticTypingRowDescent.result false Q j x).
Proof. pose proof(eq_subst G i j (ArithmeticTypingRowDescent.result false(rename_parameters S Q)(Var 0)(shift_term x)))as h.
 unfold ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.inst in h;rewrite !ArithmeticTypingRowDescent.result_sub,!parameters_inst,!instantiate_shift_term in h;exact(h eq old). Qed.
(** An optional grammar bit restricts the induction to descendants of
    application-free input terms. The remaining four inputs are the
    parameters of the real retained valuation. *)
Section Guard.
Variable guarded:bool.
Local Abbreviation member:=ArithmeticFiniteComprehension.member.
Definition gate (r s:nat->term) P:=if guarded then Imp(member(r 6)(s 5))P else P.
Definition witness G (r:nat->term)t:=if guarded then derives G(member(r 6)t) else unit.
Definition width:=if guarded then 7 else 4.
Definition checked Q K N F v r s:=gate r s(test Q K N F v r s).
Lemma checked_ren Q K N F v r s f:rename_formula f(checked Q K N F v r s)=checked(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(O.rename_parameters f F)(rn f v)(ren f r)(ren f s).
Proof. unfold checked,gate;destruct guarded;cbn [rename_formula];rewrite ?ArithmeticFiniteSetActions.member_rename,test_ren;reflexivity. Qed.
Lemma checked_sub Q K N F v r s f:subst_formula f(checked Q K N F v r s)=checked(subst_parameters f Q)(subst_parameters f K)(subst_parameters f N)(O.subst_parameters f F)(sub f v)(fun i=>sub f(r i))(fun i=>sub f(s i)).
Proof. unfold checked,gate;destruct guarded;cbn [subst_formula];rewrite ?ArithmeticFiniteSetActions.member_subst,D.test_sub;reflexivity. Qed.
Lemma checked_ext Q K N F v r t s z (roots:forall i,i<width->r i=t i)(node:forall i,i<12->s i=z i):checked Q K N F v r s=checked Q K N F v t z.
Proof. unfold checked,gate,width in *;destruct guarded;[rewrite (roots 6),(node 5) by lia;f_equal|];apply ext;[intros i hi;apply roots;lia|exact node|exact roots|exact node]. Qed.
Definition gpoint Q K N F v r i (s:nat->term):=Imp(Eq(s 0)i)(checked Q K N F v r s).
Definition grow Q K N F v (r:nat->term)i:=alls 12(cap F v)(gpoint(up_parameters 12 Q)(up_parameters 12 K)(up_parameters 12 N)(O.up_parameters 12 F)(up 12 v)(fun j=>up 12(r j))(up 12 i)Var).
Lemma grow_ren Q K N F v r i g:rename_formula g(grow Q K N F v r i)=grow(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(O.rename_parameters g F)(rn g v)(ren g r)(rn g i).
Proof.
 unfold grow;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,D.cap_ren;unfold gpoint;cbn [rename_formula];rewrite checked_ren,!up_parameters_rename,O.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename.
 f_equal;f_equal;apply checked_ext.
 - intros j _;apply ArithmeticBoundedClauseSyntax.up_rename.
 - intros j h;unfold ren;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h.
Qed.
Lemma grow_sub Q K N F v r i g:subst_formula g(grow Q K N F v r i)=grow(subst_parameters g Q)(subst_parameters g K)(subst_parameters g N)(O.subst_parameters g F)(sub g v)(fun j=>sub g(r j))(sub g i).
Proof.
 unfold grow,cap;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_term];rewrite ArithmeticTermTowerBounds.iterate_subst;unfold gpoint;cbn [subst_formula];
 rewrite checked_sub,!up_parameters_subst,O.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up.
 f_equal;f_equal;apply checked_ext.
 - intros j _;apply ArithmeticGroundHornSyntax.lifted_up.
 - intros j h;cbn [subst_term];apply ArithmeticGroundHornSyntax.lifts_before;exact h.
Qed.
Lemma grow_ext Q K N F v r t i (rt:forall j,j<width->r j=t j):grow Q K N F v r i=grow Q K N F v t i.
Proof. unfold grow,gpoint;f_equal;f_equal;apply checked_ext;[intros j hj;rewrite rt by assumption;reflexivity|reflexivity]. Qed.
Definition gpredicate Q K N F v r:=grow(rename_parameters S Q)(rename_parameters S K)(rename_parameters S N)(O.rename_parameters S F)(shift_term v)(ren S r)(Var 0).
Lemma gbounded_row Q K N F v r i:bounded(grow Q K N F v r i).
Proof. unfold grow,gpoint;apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[constructor|unfold checked,gate;destruct guarded;[apply bounded_imp;[apply ArithmeticBoundedDigits.digit_bounded|apply D.bounded_test]|apply D.bounded_test]]. Qed.
Lemma ginst Q K N F v r i:inst i(gpredicate Q K N F v r)=grow Q K N F v r i.
Proof. unfold gpredicate,inst;rewrite grow_sub,!parameters_inst,O.parameters_inst,instantiate_shift_term;apply grow_ext;intros j _;apply instantiate_shift_term. Qed.
Lemma hn Q:subst_parameters next_subst(rename_parameters S Q)=rename_parameters S Q.
Proof. unfold subst_parameters,rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext,next_shift. Qed.
Lemma on F:O.subst_parameters next_subst(O.rename_parameters S F)=O.rename_parameters S F.
Proof. unfold O.subst_parameters,O.rename_parameters;rewrite O.map_parameters_compose;apply O.map_parameters_ext,next_shift. Qed.
Lemma gnext Q K N F v r:subst_formula next_subst(gpredicate Q K N F v r)=grow(rename_parameters S Q)(rename_parameters S K)(rename_parameters S N)(O.rename_parameters S F)(shift_term v)(ren S r)(Succ(Var 0)).
Proof. unfold gpredicate;rewrite grow_sub,!hn,on,next_shift;apply grow_ext;intros j _;apply next_shift. Qed.
Definition gintro G Q K N F v r i (go:forall J g s,mv G J g->derives J(Eq(s 0)(rn g i))->derives J(checked(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(O.rename_parameters g F)(rn g v)(ren g r)s)):
 derives G(grow Q K N F v r i).
Proof. unfold grow,gpoint;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply(go _ (fun j=>12+j)Var);[intros X d;apply under,ArithmeticBoundedQuantifierBlocks.push;exact d|apply here]. Qed.
Definition guse G Q K N F v r i s (gall:derives G(grow Q K N F v r i))(stamp:derives G(Eq(s 0)i))(q:derives G(bp Q v))(p:derives G(bp K(ceiling v)))(state:derives G(D.state Q K N F v r s))(kept:witness G r(s 5)):derives G(D.result F s).
Proof.
 pose(bounds:=D.fit _ _ _ _ _ _ _ _ q p state).
 pose proof(ArithmeticUniversalBlocks.assigned 12 G _ _ s bounds gall)as h;unfold gpoint in h;cbn [subst_formula]in h.
 rewrite checked_sub,!parameters_assign,O.parameters_assign,!ArithmeticLocalAssignments.assign_up in h.
 assert(z:assign 12 s 0=s 0)by(apply ArithmeticLocalAssignments.assign_before;lia).
 cbn [subst_term]in h;rewrite z in h.
 pose(v0:=imp_elim _ _ _ h stamp).
 assert(valid:derives G(checked Q K N F v r s)).
 {eapply eq_rect;[exact v0|apply checked_ext];[intros j _;apply ArithmeticLocalAssignments.assign_up|intros j l;apply ArithmeticLocalAssignments.assign_before;exact l]. }
 eapply imp_elim;[|exact state]. unfold checked,gate in valid;unfold witness in kept;destruct guarded;[eapply imp_elim;[exact valid|exact kept]|exact valid].
Qed.
Definition gzero G Q K N F v r:derives G(grow Q K N F v r Zero).
Proof.
 apply gintro;intros J g s m stamp;unfold checked,gate;destruct guarded;[apply imp_intro|];apply imp_intro,false_elim.
 all:match goal with |- derives (?SS::?J0) _=>pose(ss:=here J0 SS)end.
 all:pose(occ:=and_left _ _ _ (and_right _ _ _ ss));pose(typed:=and_left _ _ _ occ).
 all:eapply ArithmeticTypingRowDescent.no_row;[exact(and_left _ _ _ typed)|eapply retime;[repeat apply under;exact stamp|exact(and_right _ _ _ occ)]].
Qed.
Definition gall G Q K N F v r (go:forall J g i,mv G J g->derives J(grow(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(O.rename_parameters g F)(rn g v)(ren g r)i)->
 derives J(grow(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(O.rename_parameters g F)(rn g v)(ren g r)(Succ i))):derives G(All(gpredicate Q K N F v r)).
Proof. apply ArithmeticOrderDeductions.induct;[apply gbounded_row|rewrite ginst;apply gzero|rewrite gnext;apply all_intro,imp_intro;eapply(go _ S (Var 0));[intros X d;apply under,renaming;exact d|apply here]]. Qed.
End Guard.
Definition row:=grow false. Definition row_ren:=grow_ren false. Definition row_sub:=grow_sub false. Definition row_ext:=grow_ext false.
Definition predicate:=gpredicate false. Definition inst:=ginst false. Definition intro:=gintro false. Definition zero:=gzero false. Definition all:=gall false.
Definition use G Q K N F v r i s (rows:derives G(row Q K N F v r i))(stamp:derives G(Eq(s 0)i))(q:derives G(bp Q v))(p:derives G(bp K(ceiling v)))(st:derives G(D.state Q K N F v r s)):
 derives G(D.result F s):=guse false G Q K N F v r i s rows stamp q p st tt.
End ArithmeticFusedPathDeclarationProductClock.
Print Assumptions ArithmeticFusedPathDeclarationProductClock.use.
Print Assumptions ArithmeticFusedPathDeclarationProductClock.all.
