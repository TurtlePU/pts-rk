(** Open one accepted zero-rank row at its literal source constructor.
    The recursive rows are the entries for the two physical children. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews LinkFunction.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceCoherence Require Import Untagged.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition image k a:=nth 1 (fields k a) Zero.
Lemma image_ren k a f:rn f(image k a)=image k (act f a).
Proof. destruct k;cbv iota beta zeta delta [image fields Untagged.target form TypingProgram.prod TypingProgram.ap TypingProgram.sort nth act];
 repeat first[rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename];reflexivity. Qed.
Lemma table_ren V H f:rename_formula f(table V H)=table(rn f V)(rn f H).
Proof. unfold table;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Lemma row_ren V H x y f:rename_formula f(row V H x y)=row(rn f V)(rn f H)(rn f x)(rn f y).
Proof. unfold row;rewrite fact_rename;reflexivity. Qed.
Definition kids G V H k a:=PassRows.outcome_rows G H(Succ V)(children k a).
Lemma kids_ren G J f V H k a (m:mv G J f)(K:kids G V H k a):kids J(rn f V)(rn f H)k(act f a).
Proof.
 intros j q xs hit;destruct k;destruct j as [|[|j]];cbn [children nth_error] in hit;try discriminate;
 try(destruct j;discriminate);inversion hit;subst;
 first [pose proof(m _ (K 0 _ _ eq_refl))as h;rewrite fact_rename in h;exact h|
        pose proof(m _ (K 1 _ _ eq_refl))as h;rewrite fact_rename in h;exact h].
Qed.
Lemma inner k:ArithmeticRelativeHornSyntax.recursive(rule k)=map request(children k Var).
Proof. destruct k;reflexivity. Qed.
Lemma open_row G V H x y Z (M:derives G(table V H))(P:derives G(row V H x y))
 (use:forall k J f a,mv G J f->derives J(Eq(form k(a 0)(a 1))(rn f x))->
   derives J(Eq(image k a)(rn f y))->kids J(rn f V)(rn f H)k a->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|eapply ArithmeticRelativeHornCases.member_instance;
 [exact M|exact(and_left _ _ _ P)|exact(and_right _ _ _ P)]].
 assert(one:forall k,ArithmeticRelativeHornCases.branch(rule k)G V Zero Zero H(Succ V)(invoke Code[x;y])Z).
 { intro k;unfold ArithmeticRelativeHornCases.branch.
   set(r:=rule k);set(n:=ArithmeticClauseFormula.local_count(ArithmeticRelativeHornSyntax.body r)).
   pose(E:=here(ArithmeticBoundedQuantifierBlocks.context n V G)
    (ArithmeticRelativeHornActions.matrix r Zero Zero H(Succ V)(invoke Code[x;y]))).
   match type of E with derives ?J _ =>
    pose(F:=ArithmeticRelativeHornArguments.argument J r Zero Zero H(Succ V) Code (fields k Var)[x;y]) end.
   apply(use k _ (fun j=>n+j) Var (ArithmeticSourceModelWitnesses.under_block n G _ _)).
   - exact(F 0 eq_refl E).
   - exact(F 1 eq_refl E).
   - intros j o xs hit;eapply(ArithmeticRelativeHornArguments.recursive_premise _ r Zero Zero H(Succ V) _ j o xs);
     [unfold r;rewrite inner;eapply PassRows.query_length,hit|
      unfold r;rewrite inner;eapply PassRows.query_at,hit|exact E]. }
 repeat split;first [apply one|exact tt].
Qed.
Lemma at_form G V H k a y Z (M:derives G(table V H))(P:derives G(row V H(form k (a 0)(a 1))y))
 (use:forall J f b,mv G J f->derives J(Eq(form k(b 0)(b 1))(form k(rn f(a 0))(rn f(a 1))))->
   derives J(Eq(image k b)(rn f y))->kids J(rn f V)(rn f H)k b->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(open_row _ _ _ _ _ _ M P);intros i J f b m X Y kids';rewrite RawViews.form_ren in X.
 assert(same:forall p q:shape,{p=q}+{p<>q})by decide equality.
 destruct(same i k)as [->|different];[exact(use J f b m X Y kids')|].
 apply false_elim;exact(LinkFunction.different _ _ _ _ _ _ _ different X).
Qed.
Print Assumptions open_row.
Print Assumptions at_form.
