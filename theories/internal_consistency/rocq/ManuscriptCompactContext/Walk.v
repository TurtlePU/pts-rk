(** Inspect the two real clauses for each opcode. The cons depth and the
    successor grade index both give the strict predecessor required by EA. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticOrderDeductions ArithmeticEquality.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptProbeTelescope Require DomainRow LocalRows.
From ManuscriptCompactContext Require Import State.
From ManuscriptCompactContext Require Nodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Local Abbreviation ext:=TypingProgram.extend.
Lemma before G s t z(eq:derives G(Eq s t))(ok:derives G(Le t z)):derives G(Le s z).
Proof. exact(left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ eq)ok). Qed.
Lemma localized G z n l r m s t (hn:derives G(Eq n m))(hl:derives G(Eq l s))(hr:derives G(Eq r t))
 (B:derives G(bounds z m s t)):derives G(bounds z n l r).
Proof.
 exact(and_intro _ _ _ (before _ _ _ _ hn(L _ _ _ B))(and_intro _ _ _
 (before _ _ _ _ hl(L _ _ _(R _ _ _ B)))(before _ _ _ _ hr(R _ _ _(R _ _ _ B))))).
Qed.
Lemma bounds_ren z n l r f:rename_formula f(bounds z n l r)=bounds(rn f z)(rn f n)(rn f l)(rn f r).
Proof. reflexivity. Qed.

Section Walk.
Variables(G:list formula)(e:env)(d l r:term).
Context(F:derives G(frame e))(I:derives G(past(both 2 schema)e d))(B:derives G(bounds(e 8)d l r)).
Local Ltac open_case mv :=
 let fm:=fresh "models" in let sz:=fresh "sizes" in
 pose proof(mv _ F)as fm;rewrite frame_ren in fm;
 pose proof(mv _ B)as sz;rewrite bounds_ren in sz;rewrite out_ren.
Lemma context (H:derives G(row true(e 0)(e 1)d l r)):derives G(output e true d l r).
Proof.
 eapply(LocalRows.inspect _ _ _ _ _ DomainRow.contexts _ _ _ DomainRow.group DomainRow.context_family (source _ _ F)H).
 intros k valid;destruct k;cbn in valid;try solve[exfalso;intuition discriminate];
 intros J f a mv local head children originals;open_case mv.
 - pose(sz:=localized _ _ _ _ _ _ _ _ (head 0)(head 1)(head 2)sizes).
   exact(out_equal _ _ true _ _ _ _ _ _ (head 0)(head 1)(head 2)(Nodes.empty _ _ models sz)).
 - pose(sz:=localized _ _ _ _ _ _ _ _ (head 0)(head 1)(head 2)sizes).
   eapply(out_equal _ _ true _ _ _ _ _ _ (head 0)(head 1)(head 2)).
   refine(Nodes.cons _ _ models (a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(a 6) sz _ (children 1 _ _ eq_refl)(originals 0 _ _ eq_refl)).
   pose proof(mv _ I)as prior;rewrite past_ren in prior.
   apply(State.child _ true _ _ _ _ _ prior (right_equality _ _ _ _ (head 0)(reflexive _ _))(children 0 _ _ eq_refl)).
   apply and_intro;[apply ArithmeticCallBounds.forget_successor;exact(L _ _ _ sz)|apply and_intro].
   + exact(fst(Nodes.split_ext _ _ _ _ (L _ _ _(R _ _ _ sz)))).
   + exact(fst(Nodes.split_ext _ _ _ _ (R _ _ _(R _ _ _ sz)))).
Qed.
Lemma grade (H:derives G(row false(e 0)(e 1)d l r)):derives G(output e false d l r).
Proof.
 eapply(LocalRows.inspect _ _ _ _ _ grades _ _ _ grade_group grade_family (source _ _ F)H).
 intros k valid;destruct k;cbn in valid;try solve[exfalso;intuition discriminate];
 intros J f a mv local head children originals;open_case mv.
 - pose(sz:=localized _ _ _ _ _ _ _ _ (head 1)(head 0)(head 2)sizes).
   exact(out_equal _ _ false _ _ _ _ _ _ (head 1)(head 0)(head 2)(Nodes.newest _ _ models _ _ sz)).
 - pose(sz:=localized _ _ _ _ _ _ _ _ (head 1)(head 0)(head 2)sizes).
   eapply(out_equal _ _ false _ _ _ _ _ _ (head 1)(head 0)(head 2)).
   apply(Nodes.older _ _ models _ _ _ _ sz).
   pose proof(mv _ I)as prior;rewrite past_ren in prior.
   apply(State.child _ false _ _ _ _ _ prior (right_equality _ _ _ _ (head 1)(reflexive _ _))(children 0 _ _ eq_refl)).
   apply and_intro;[apply ArithmeticCallBounds.forget_successor;exact(L _ _ _ sz)|apply and_intro].
   + exact(fst(Nodes.split_ext _ _ _ _ (L _ _ _(R _ _ _ sz)))).
   + exact(R _ _ _(R _ _ _ sz)).
Qed.
End Walk.
Lemma advance G e d b (F:derives G(subst_formula e(frame Var)))(I:derives G(past(both 2 schema)e d)):
 derives G(instance 2 schema b e d Var).
Proof.
 rewrite frame_sub in F;rewrite point;unfold goal;apply imp_intro,imp_intro.
 match goal with |-derives (?B::?H::?J) _ =>pose(bound:=here (H::J) B);pose(row0:=under _ B _ (here J H))end.
 destruct b;[eapply context|eapply grade];first[apply under,under;exact F|apply under,under;exact I|exact bound|exact row0].
Qed.
Theorem run G e b n l r (F:derives G(frame e))(B:derives G(bounds(e 8)n l r))(H:derives G(row b(e 0)(e 1)n l r)):
 derives G(output e b n l r).
Proof.
 pose proof(BoundedWalk.all 2 schema(frame Var)small advance G e ltac:(rewrite frame_sub;exact F))as A.
 pose proof(all_elim _ _ n A)as cell;rewrite prop_inst in cell;exact(State.read _ _ _ _ _ _ cell H B).
Qed.
Print Assumptions run.
