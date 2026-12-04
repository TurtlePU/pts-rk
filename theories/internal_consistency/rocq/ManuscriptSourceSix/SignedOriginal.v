(** Three source equality handlers on their literal lists of child codes.
    A transitivity midpoint is opened once from a bounded formation packet. *)
From ManuscriptSourceSix Require Export SignedGraft.
From ManuscriptArithmeticDecoration Require Import TagInduction SubjectTags TagPackets Storage.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Import ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Definition location e B t:=ArithmeticBoundedQuantifierBlocks.exists_block 5 B
 (SignedFamily.selected(act(up 5)e)(up 5 t)(from_slots Var 0)).
Lemma location_small e B t:bounded(location e B t).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,selected_small. Qed.
Lemma location_ren e B t f:rename_formula f(location e B t)=location(act(rn f)e)(rn f B)(rn f t).
Proof. unfold location;rewrite ArithmeticBoundedClauseSyntax.block_rename,sel_ren,ArithmeticBoundedClauseSyntax.up_rename.
 unfold SignedFamily.selected,act;cbn beta;rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma save G e B t a (bounds:site_fits G B a)(at_site:derives G(SignedFamily.selected e t a)):derives G(location e B t).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G 5 B _ (SignedFamily.registers a a)).
 - intros i hi;apply bounds;lia.
 - rewrite sel_sub,ArithmeticLocalAssignments.assign_up;unfold SignedFamily.selected,act;cbn beta;rewrite !ArithmeticLocalAssignments.assign_up.
   destruct a;exact at_site.
Qed.
Lemma choose G e B t Z (given:derives G(location e B t))
 (use:forall J f,extends G J f->forall a,site_fits J(rn f B)a->
 derives J(SignedFamily.selected(act(rn f)e)(rn f t)a)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact given].
 apply(use _ _ (under_block 5 G B _) (from_slots Var 0));[|apply here].
 intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]] range;try lia;
 apply under,ArithmeticClauseAssignments.variable_bound;lia.
Qed.
Definition key k params j cs:=pair_term j(pair_term(pair_term(nc k)(codes params))(codes cs)).
Definition kids e cs js:=fact(e 1)(Succ(e 0))Children[codes cs;codes js].
Definition label e s t A:=ej(e 8)(e 9)s t A.
Definition original e:=model(e 0)(e 1)(Succ(e 0)).
Lemma tag9 G e B l r A p (R:derives G(original e))(work:local G e B)
 (children:derives G(kids e [p] [label e l r A]))
 (ih:derives G(claim e B B p l r A)):
 derives G(claim e B(Workspace.price B)(key 9 [e 8;e 9;l;r;A](label e r l A)[p]) r l A).
Proof.
 pose(child:=SignedChildren.physical G(e 0)(e 1)[p][label e l r A]0 eq_refl ltac:(cbn;lia) R children).
 apply imp_intro,under,SignedSteps.symmetry;[exact work|exact(imp_elim _ _ _ ih child)].
Qed.
Lemma tag10 G e B l mid r A p q (R:derives G(original e))(work:local G e B)
 (children:derives G(kids e [p;q][label e l mid A;label e mid r A]))
 (left:derives G(claim e B B p l mid A))(right:derives G(claim e B B q mid r A))
 (middle:derives G(location e B mid)):
 derives G(claim e B(Workspace.price B)(key 10 [e 8;e 9;l;mid;r;A](label e l r A)[p;q]) l r A).
Proof.
 pose(C:=SignedChildren.physical G(e 0)(e 1)[p;q][label e l mid A;label e mid r A]).
 pose(L:=imp_elim _ _ _ left(C 0 eq_refl ltac:(cbn;lia) R children)).
 pose(H:=imp_elim _ _ _ right(C 1 eq_refl ltac:(cbn;lia) R children)).
 apply imp_intro,under. eapply choose;[exact middle|]. intros J f mv a size selected_mid.
 rewrite family_ren,price_ren. pose proof(mv _ L)as one;pose proof(mv _ H)as two;rewrite family_ren in one,two.
 exact(SignedSteps.transitivity _ _ _ _ _ _ _ (SignedSteps.move _ _ _ _ _ mv work) size selected_mid one two).
Qed.
Lemma tag15 G e B cap l r A T k p q (R:derives G(original e))
 (children:derives G(kids e [p;q][label e l r A;label e A T(unary TSort k)]))
 (first:derives G(claim e B cap p l r A)):
 derives G(claim e B cap(key 15 [e 8;e 9;l;r;A;T;k](label e l r T)[p;q])l r T).
Proof.
 pose(P:=SignedChildren.physical G(e 0)(e 1)[p;q][label e l r A;label e A T(unary TSort k)]0 eq_refl ltac:(cbn;lia) R children).
 apply imp_intro,under;exact(imp_elim _ _ _ first P).
Qed.
Print Assumptions location_small.
Print Assumptions tag9.
Print Assumptions tag10.
Print Assumptions tag15.
