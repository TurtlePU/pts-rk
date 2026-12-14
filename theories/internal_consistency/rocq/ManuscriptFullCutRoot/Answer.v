(** The measured proof, its actual tags, and the substitution selecting its full tag. *)
From Stdlib Require Import List Lia.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptFullCutObserver Require Schema.
From ManuscriptFormationGraph Require MeasuredRow CutState.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags RuleStorage.
From ManuscriptLookupFull Require Rows.
From ManuscriptShiftNodes Require Space.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition fields (e:env) j cap u b p h x l:=
 And(Rows.rows(e 5)(e 6)(e 3)(e 4)j cap p h(e 22)x l)(ManuscriptFullCutObserver.Schema.cut e Zero u b x).
Definition template:=fields(fun i=>Var(8+i))(Var 4)(Var 5)(Var 6)(Var 7)(Var 0)(Var 1)(Var 2)(Var 3).
Definition result e j cap u b:=locals 4(ManuscriptFullCutObserver.Schema.bound e)template[j;cap;u;b]e.

Lemma literal e j cap u b v:RoundLogic.call template(front 4 v++[j;cap;u;b])e=
 fields e j cap u b(v 0)(v 1)(v 2)(v 3).
Proof. unfold RoundLogic.call,template,fields,Rows.rows,MeasuredRow.body,Depth.tree,Depth.row,ManuscriptFullCutObserver.Schema.cut;cbn [subst_formula];
 rewrite !fact_subst,Rows.tags_sub,TagPackets.formula_sub;reflexivity. Qed.
Lemma moved e j cap u b f:rename_formula f(result e j cap u b)=result(act f e)(rn f j)(rn f cap)(rn f u)(rn f b).
Proof. unfold result;rewrite locals_ren;unfold ManuscriptFullCutObserver.Schema.bound,Space.fields;cbn[map rename_term];rewrite !TagPackets.ceiling_ren;reflexivity. Qed.
Theorem put G e j cap u b p h x l (stored:derives G(CutState.stored e j p h))(paid:le G h cap)
 (room:le G cap(e 5))(model:derives G(Rows.tags(e 5)(e 22)))
 (tags:derives G(TagPackets.ready_formula(e 5)(e 22)p x l))
 (sub:derives G(ManuscriptFullCutObserver.Schema.cut e Zero u b x)):derives G(result e j cap u b).
Proof.
 pose(fresh:=and_right _ _ _ stored). pose(tag:=and_left _ _ _ tags).
 eapply(RoundLogic.introduce G 4 _ _ _ _ (fun i=>nth i[p;h;x;l]Zero)).
 - intros [|[|[|[|i]]]] hi;try lia.
   + exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(and_left _ _ _ fresh))(Space.numeric G(e 1)(e 5))).
   + exact(transitive _ _ _ _ paid(transitive _ _ _ _ room(Space.numeric G(e 1)(e 5)))).
   + exact(transitive _ _ _ _ (RuleStorage.field_of_row _ _ _ _ _ _ 1 tag)(Space.target G(e 1)(e 5))).
   + exact(transitive _ _ _ _ (RuleStorage.field_of_row _ _ _ _ _ _ 2 tag)(Space.target G(e 1)(e 5))).
 - rewrite literal. exact(and_intro _ _ _ (and_intro _ _ _ (and_intro _ _ _ (and_left _ _ _ fresh)
   (and_intro _ _ _ (and_right _ _ _ fresh)paid))(and_intro _ _ _ model tags))sub).
Qed.
Theorem read G e j cap u b Z (answer:derives G(result e j cap u b))
 (use:forall J f,mv G J f->forall p h x l,
 derives J(Rows.rows(rn f(e 5))(rn f(e 6))(rn f(e 3))(rn f(e 4))(rn f j)(rn f cap)p h(rn f(e 22))x l)->
 derives J(ManuscriptFullCutObserver.Schema.cut(act f e)Zero(rn f u)(rn f b)x)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(RoundLogic.eliminate _ 4 _ _ _ _ _ answer);intros J f m v fits data;cbn[map]in data;rewrite literal in data.
 exact(use J f m _ _ _ _ (and_left _ _ _ data)(and_right _ _ _ data)).
Qed.
Print Assumptions put.
Print Assumptions read.
