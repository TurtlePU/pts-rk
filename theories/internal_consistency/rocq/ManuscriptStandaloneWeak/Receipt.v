From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFiniteSetActions ArithmeticHornModelSubstitution.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormationHeight Require Depth.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Definition data Q V j cap S H:=And(model Q S(Succ Q))(And(Depth.model V H)(MeasuredRow.pack Q S V H j cap)).
Definition template:=data(Var 2)(Var 3)(Var 4)(Var 5)(Var 0)(Var 1).
Definition result Q V j cap:=RoundLogic.locals 2(ArithmeticFiniteSetActions.capacity(Succ V))template[Q;V;j;cap](fun _=>Zero).
Lemma pack_sub Q S V H j cap f:subst_formula f(MeasuredRow.pack Q S V H j cap)=
 MeasuredRow.pack(subst_term f Q)(subst_term f S)(subst_term f V)(subst_term f H)(subst_term f j)(subst_term f cap).
Proof. unfold MeasuredRow.pack;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Lemma literal Q V j cap w:RoundLogic.call template(RoundLogic.front 2 w++[Q;V;j;cap])(fun _=>Zero)=data Q V j cap(w 0)(w 1).
Proof. unfold RoundLogic.call,template,data;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,Depth.model_sub,pack_sub;reflexivity. Qed.
Lemma moved Q V j cap f:rename_formula f(result Q V j cap)=result(rn f Q)(rn f V)(rn f j)(rn f cap).
Proof. unfold result;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Theorem put G Q V j cap S H (raw:derives G(model Q S(Succ Q)))(dim:derives G(Depth.model V H))
 (sr:derives G(Le S(ArithmeticFiniteSetActions.capacity(Succ V))))
 (hr:derives G(Le H(ArithmeticFiniteSetActions.capacity(Succ V))))
 (proof:derives G(MeasuredRow.pack Q S V H j cap)):derives G(result Q V j cap).
Proof. eapply(RoundLogic.introduce G 2 _ template _ _ (fun i=>match i with 0=>S|_=>H end)).
 - intros [|[|i]] bound;try lia;assumption.
 - rewrite literal;exact(and_intro _ _ _ raw(and_intro _ _ _ dim proof)).
Qed.
Theorem read G Q V j cap Z (p:derives G(result Q V j cap))
 (use:forall J f,mv G J f->forall S H,derives J(model(rn f Q)S(Succ(rn f Q)))->derives J(Depth.model(rn f V)H)->
 derives J(MeasuredRow.pack(rn f Q)S(rn f V)H(rn f j)(rn f cap))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 2 _ _ _ _ _ p);intros J f m w fits rows;cbn [map]in rows;rewrite literal in rows.
 exact(use J f m(w 0)(w 1)(and_left _ _ _ rows)(and_left _ _ _(and_right _ _ _ rows))(and_right _ _ _(and_right _ _ _ rows))).
Qed.
Print Assumptions read.
