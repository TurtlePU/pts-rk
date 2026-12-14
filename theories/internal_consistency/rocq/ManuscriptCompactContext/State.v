(** Bounded course-of-values on telescope depth or grade lookup index.
    The two other fields are bounded by the donor six-rule carrier. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticRelativeHornActions ArithmeticCallArguments ArithmeticArgumentPruning ArithmeticOrderDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptCompactContext Require Support.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition frame(e:env):=And(model(e 2)(e 3)(Succ(e 2)))(And(TypingProgram.model(e 0)(e 3)(Succ(e 2))(e 1))
 (And(model(e 4)(e 5)(Succ(e 4)))(And(TypingProgram.model(e 6)(e 5)(Succ(e 4))(e 7))
 (And(Le(Support.width(e 8))(e 4))(Le(Support.width(e 8))(e 6)))))).
Lemma frame_sub e s:subst_formula s(frame e)=frame(mapped(subst_term s)e).
Proof. unfold frame,model,TypingProgram.model,Support.width;cbn [subst_formula];rewrite !ArithmeticLeastModelSubstitution.least_subst,
 !ArithmeticHornModelSubstitution.original_operator_subst,!ArithmeticHornModelSubstitution.relative_operator_subst,
 ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma frame_ren e f:rename_formula f(frame e)=frame(mapped(rn f)e).
Proof. unfold frame,Support.width;cbn [rename_formula];rewrite !ArithmeticCheckerFacts.model_rename,!TypingViews.model_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Section Models.
Variables(G:list formula)(e:env)(F:derives G(frame e)).
Definition old:=and_left _ _ _ F.
Definition source:=and_left _ _ _(and_right _ _ _ F).
Definition dest:=and_left _ _ _(and_right _ _ _(and_right _ _ _ F)).
Definition six:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))).
Definition funding:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))).
Definition raw_room:=and_left _ _ _ funding.
Definition six_room:=and_right _ _ _ funding.
End Models.
Definition row (b:bool)V H n l r:=if b then fact H(Succ V)Children[n;l;r] else fact H(Succ V)Maximum[l;n;r].
Definition output e (b:bool)n l r:=if b then And(row true(e 6)(e 7)n l r)(fact(e 5)(Succ(e 4))Context[n;l])
 else row false(e 6)(e 7)n l r.
Definition bounds z n l r:=And(Le n z)(And(Le l z)(Le r z)).
Definition goal e b n l r:=Imp(row b(e 0)(e 1)n l r)(Imp(bounds(e 8)n l r)(output e b n l r)).
Definition schema b:=goal(fun j=>Var(3+j))b(Var 2)(Var 0)(Var 1).
Lemma point b e n x:instance 2 schema b e n x=goal e b n(x 0)(x 1).
Proof. destruct b;unfold instance,schema,goal,output,row,bounds;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. destruct b;unfold schema,goal,bounds,output,row;repeat first[apply fact_bounded|apply bounded_and|apply bounded_imp|constructor]. Qed.
Lemma out_ren e b n l r f:rename_formula f(output e b n l r)=output(mapped(rn f)e)b(rn f n)(rn f l)(rn f r).
Proof. destruct b;unfold output,row;cbn[rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma out_equal G e b n l r m s t (hn:derives G(Eq n m))(hl:derives G(Eq l s))(hr:derives G(Eq r t))
 (out:derives G(output e b n l r)):derives G(output e b m s t).
Proof. destruct b;[apply and_intro;[eapply ArithmeticCallArguments.three_equal;[exact hn|exact hl|exact hr|exact(and_left _ _ _ out)]|
 eapply two_equal;[exact hn|exact hl|exact(and_right _ _ _ out)]]|eapply ArithmeticCallArguments.three_equal;[exact hl|exact hn|exact hr|exact out]]. Qed.
Lemma read G b e d l r (cell:derives G(at_index(both 2 schema)e d))(H:derives G(row b(e 0)(e 1)d l r))
 (B:derives G(bounds(e 8)d l r)):derives G(output e b d l r).
Proof.
 pose(x:=fun i=>nth i[l;r]Zero).
 assert(fit:forall i,i<2->derives G(Le(x i)(e 0))).
 { destruct b;intros [|[|i]] hi;try lia;first[exact(Workspace.field _ _ _ _ _ 1 H)|exact(Workspace.field _ _ _ _ _ 2 H)|exact(Workspace.field _ _ _ _ _ 0 H)]. }
 pose proof(BoundedWalk.read _ 2 schema b e d x cell fit)as go;rewrite point in go.
 exact(imp_elim _ _ _ (imp_elim _ _ _ go H) B).
Qed.
Lemma child G b e root d l r (I:derives G(past(both 2 schema)e root))(lt:derives G(Le(Succ d)root))
 (H:derives G(row b(e 0)(e 1)d l r))(B:derives G(bounds(e 8)d l r)):derives G(output e b d l r).
Proof.
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I lt)as P;rewrite prop_inst in P.
 exact(read _ _ _ _ _ _ P H B).
Qed.
