(** Strong signed induction must accept independently selected physical
    formation proofs for the two endpoints. A transitivity step can then
    instantiate both children at one actual midpoint occurrence. *)
From ManuscriptSourceSix Require Export SignedRows.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax
 ArithmeticLocalAssignments ArithmeticBoundedBlockMapping ArithmeticContextInsertionSyntax ArithmeticTypedVariable
 ArithmeticDigitSubstitution ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticClauseAssignments ArithmeticFormulaActions ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation sh:=shift_term.
Definition act (f:term->term)(e:nat->term):=fun i=>f(e i).
(** Frame slots are original width, model, tagger, joint width, joint model,
    original service, service membership bound, numeric depth, coded depth and context. *)
Record site:=occ {classifier:term; proof:term; full:term; marks:term; erased:term}.
Definition map_site (f:term->term)a:=occ(f(classifier a))(f(proof a))(f(full a))(f(marks a))(f(erased a)).
Definition selected (e:nat->term)t a:=And(fact(e 1)(Succ(e 0))Tree[proof a;tj(e 8)(e 9)t(classifier a)])
 (And(TagPackets.ready_formula(e 0)(e 2)(proof a)(full a)(marks a))
 (And(SignedRows.er(e 3)(e 4)(e 7)(full a)(erased a))(fact(e 5)(e 6)Scope[e 7;erased a]))).
Definition answer (e:nat->term) cap x y:=BEx cap (SignedRows.row(sh(e 3))(sh(e 4))(sh(e 7))(Var 0)(sh x)(sh y)).
Definition at_sites e cap l r a b:=Imp(And(selected e l a)(selected e r b))(answer e cap(erased a)(erased b)).
Definition from_slots (a:nat->term) z:=occ(a z)(a(S z))(a(S(S z)))(a(S(S(S z))))(a(S(S(S(S z))))).
Definition family e B cap l r:=ArithmeticBoundedQuantifierBlocks.alls 10 B
 (at_sites(act(up 10)e)(up 10 cap)(up 10 l)(up 10 r)(from_slots Var 0)(from_slots Var 5)).
Lemma sel_sub e t a f:subst_formula f(selected e t a)=selected(act(st f)e)(st f t)(map_site(st f)a).
Proof. unfold selected,SignedRows.er;cbn[subst_formula];rewrite !fact_subst,TagPackets.formula_sub;
 unfold tj;cbn[map];rewrite ArithmeticTypedVariable.unary_subst,!ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma answer_sub e cap x y f:subst_formula f(answer e cap x y)=answer(act(st f)e)(st f cap)(st f x)(st f y).
Proof. unfold answer,BEx,SignedRows.row;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term lift_subst];
 rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma sites_sub e cap l r a b f:subst_formula f(at_sites e cap l r a b)=
 at_sites(act(st f)e)(st f cap)(st f l)(st f r)(map_site(st f)a)(map_site(st f)b).
Proof. unfold at_sites;cbn[subst_formula];rewrite !sel_sub,answer_sub;reflexivity. Qed.
Lemma sel_ren e t a f:rename_formula f(selected e t a)=selected(act(rn f)e)(rn f t)(map_site(rn f)a).
Proof. unfold selected,SignedRows.er;cbn[rename_formula];rewrite !fact_rename,TagPackets.formula_ren;
 cbn[map];rewrite ArithmeticTypedSourceTreeViews.tj_rename;reflexivity. Qed.
Lemma answer_ren e cap x y f:rename_formula f(answer e cap x y)=answer(act(rn f)e)(rn f cap)(rn f x)(rn f y).
Proof. unfold answer,BEx,SignedRows.row;cbn[rename_formula];rewrite fact_rename;cbn[rename_term map];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma sites_ren e cap l r a b f:rename_formula f(at_sites e cap l r a b)=
 at_sites(act(rn f)e)(rn f cap)(rn f l)(rn f r)(map_site(rn f)a)(map_site(rn f)b).
Proof. unfold at_sites;cbn[rename_formula];rewrite !sel_ren,answer_ren;reflexivity. Qed.
Lemma family_ren e B cap l r f:rename_formula f(family e B cap l r)=family(act(rn f)e)(rn f B)(rn f cap)(rn f l)(rn f r).
Proof. unfold family;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,sites_ren,!ArithmeticBoundedClauseSyntax.up_rename.
 unfold at_sites,selected,answer,act;cbn beta;rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma selected_small e t a:bounded(selected e t a).
Proof. unfold selected;apply bounded_and;[apply fact_bounded|apply bounded_and].
 - unfold TagPackets.ready_formula;apply bounded_and;[apply fact_bounded|apply bounded_and;constructor].
 - apply bounded_and;apply fact_bounded. Qed.
Lemma small e B cap l r:bounded(family e B cap l r).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;
 [apply bounded_and;apply selected_small|apply bounded_ex,fact_bounded]. Qed.
Definition registers a b:=SignedRows.regs[classifier a;proof a;full a;marks a;erased a;classifier b;proof b;full b;marks b;erased b].
Definition fits G B a b:=forall i,i<10->derives G(Le(registers a b i)B).
Lemma read G e B cap l r a b (all:derives G(family e B cap l r))(bounds:fits G B a b)
 (left:derives G(selected e l a))(right:derives G(selected e r b)):derives G(answer e cap(erased a)(erased b)).
Proof.
 pose proof(ArithmeticUniversalBlocks.assigned 10 G B _ (registers a b) bounds all)as D.
 rewrite sites_sub,!ArithmeticLocalAssignments.assign_up in D.
 unfold at_sites,selected,answer,act in D;cbn beta in D;rewrite !ArithmeticLocalAssignments.assign_up in D.
 destruct a,b;exact(imp_elim _ _ _ D (and_intro _ _ _ left right)).
Qed.
Lemma introduce G e B cap l r
 (use:forall J f,extends G J f->forall a b, fits J(rn f B)a b->
 derives J(selected(act(rn f)e)(rn f l)a)->derives J(selected(act(rn f)e)(rn f r)b)->
 derives J(answer(act(rn f)e)(rn f cap)(erased a)(erased b))):derives G(family e B cap l r).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?F::?J) _=>pose(mv:=under_block 10 G B F);pose(h:=here J F)end.
 apply(use _ _ mv (from_slots Var 0)(from_slots Var 5));[|exact(and_left _ _ _ h)|exact(and_right _ _ _ h)].
 intros i range;apply under;destruct i as [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];try lia;
 apply ArithmeticClauseAssignments.variable_bound;lia.
Qed.
Lemma write G e cap x y q (row:derives G(SignedRows.row(e 3)(e 4)(e 7)q x y))(bound:derives G(Le q cap)):
 derives G(answer e cap x y).
Proof. apply(ex_intro _ _ q);unfold inst,SignedRows.row;cbn[subst_formula];rewrite fact_subst;
 cbn[map subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;assumption. Qed.
Lemma open_answer G e cap x y Z (given:derives G(answer e cap x y))
 (use:forall J f,extends G J f->forall q,derives J(Le q(rn f cap))->
 derives J(SignedRows.row(rn f(e 3))(rn f(e 4))(rn f(e 7))q(rn f x)(rn f y))->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply ex_elim;[exact given|]. apply(use _ _ (under_binder G _) (Var 0));[eapply and_left,here|eapply and_right,here]. Qed.
Print Assumptions small.
Print Assumptions read.
Print Assumptions introduce.
