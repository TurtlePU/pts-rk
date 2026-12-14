(** Both tagger outputs belong to the same key as the measured typing. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticFiniteSetActions ArithmeticTypedSourceTreeViews ArithmeticIteratedEnvironmentBounds.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags TagInductionRules Storage.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Definition limit V:=ArithmeticFiniteSetActions.capacity(Succ V).
Definition tags W K:=SubjectTags.model(Storage.ceiling W)K.
Definition rows W R V H j c p h K d m:=And(MeasuredRow.body W R V H j c p h)
 (And(tags W K)(TagPackets.ready_formula W K p d m)).
Definition template:=rows(Var 5)(Var 6)(Var 7)(Var 8)(Var 9)(Var 10)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4).
Definition packet W R V H j c:=RoundLogic.locals 5(limit V)template[W;R;V;H;j;c](fun _=>Zero).
Lemma tags_sub W K f:subst_formula f(tags W K)=tags(st f W)(st f K).
Proof. unfold tags,SubjectTags.model,SubjectTags.table;rewrite ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst;cbn [subst_term];rewrite TagPackets.ceiling_sub;reflexivity. Qed.
Lemma literal W R V H j c a:RoundLogic.call template(RoundLogic.front 5 a++[W;R;V;H;j;c])(fun _=>Zero)=
 rows W R V H j c(a 0)(a 1)(a 2)(a 3)(a 4).
Proof. unfold RoundLogic.call,template,rows,MeasuredRow.body,Depth.tree,Depth.row;cbn [subst_formula];
 rewrite !fact_subst,tags_sub,TagPackets.formula_sub;reflexivity. Qed.
Lemma sub W R V H j c f:subst_formula f(packet W R V H j c)=packet(st f W)(st f R)(st f V)(st f H)(st f j)(st f c).
Proof. unfold packet;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Lemma moved W R V H j c f:rename_formula f(packet W R V H j c)=packet(rn f W)(rn f R)(rn f V)(rn f H)(rn f j)(rn f c).
Proof. unfold packet;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma small W R V H j c:bounded(packet W R V H j c).
Proof.
 apply RoundLogic.locals_bounded;unfold template,rows,MeasuredRow.body,Depth.tree,Depth.row,tags,SubjectTags.model,
  SubjectTags.table,TagPackets.ready_formula,SubjectTags.row,Storage.paid.
 repeat first[apply fact_bounded|apply bounded_and|apply(ArithmeticLeastModelSubstitution.least_bounded _ _ _
  (ArithmeticRelativeHornSyntax.operator_bounded _ _ _ _))|constructor].
Qed.
Theorem put G W R V H j c a (fits:forall i,i<5->derives G(Le(a i)(limit V)))
 (actual:derives G(rows W R V H j c(a 0)(a 1)(a 2)(a 3)(a 4))):derives G(packet W R V H j c).
Proof. eapply(RoundLogic.introduce G 5 _ _ _ _ a fits);rewrite literal;exact actual. Qed.
Theorem read G W R V H j c Z (old:derives G(packet W R V H j c))
 (use:forall J f,mv G J f->forall a,(forall i,i<5->derives J(Le(a i)(limit(rn f V))))->
 derives J(rows(rn f W)(rn f R)(rn f V)(rn f H)(rn f j)(rn f c)(a 0)(a 1)(a 2)(a 3)(a 4))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 5 _ _ _ _ _ old);intros J f m a fits actual;cbn [map]in actual;rewrite literal in actual;exact(use _ _ m a fits actual). Qed.
Print Assumptions small.
Print Assumptions read.
