(** Bounded induction over the number of completed rounds. Parameter slots
    0, 1 and 2 hold the length, largest state digit and initial state. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticFiniteChoiceConstruction ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticDigitSubstitution.
From ManuscriptPassRounds Require Export RoundPath.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition current E L T x i (e:env):=And(Le x(e 1))(And(intact E T(e 1)(e 2)i x e)(call L[i;x]e)).
Definition current_code E L:=current E L (Var 0)(Var 1)(Var 2)(tailvars 3).
Lemma current_exact E L T x i e:call(current_code E L)[T;x;i]e=current E L T x i e.
Proof. unfold call at 1;unfold current_code,current,intact;cbn [subst_formula];
 rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_subst,rows_sub,call_sub;reflexivity. Qed.
Definition state E L i (e:env):=locals 2 (Add(e 1)(tape_limit(e 1)i))(current_code E L)[i]e.
Lemma state_small E L i e (BE:bounded E)(BL:bounded L):bounded(state E L i e).
Proof. apply locals_bounded;unfold current_code,current,intact;repeat apply bounded_and;
 first [apply rows_small,BE|apply ArithmeticBoundedDigits.digit_bounded|apply call_bounded,BL|constructor]. Qed.
Lemma state_ext E L i e g (h:forall j,e j=g j):state E L i e=state E L i g.
Proof. unfold state,locals;rewrite h;f_equal;apply call_ext;intro j;unfold mapped;rewrite h;reflexivity. Qed.
Lemma state_sub E L i e f:subst_formula f(state E L i e)=state E L(st f i)(mapped(st f)e).
Proof. unfold state;rewrite locals_sub;reflexivity. Qed.
Lemma state_ren E L i e f:rename_formula f(state E L i e)=state E L(rn f i)(mapped(rn f)e).
Proof. unfold state;rewrite locals_ren;reflexivity. Qed.
Lemma write_state G E L T x i e (X:derives G(Le x(e 1)))(H:derives G(intact E T(e 1)(e 2)i x e))
 (P:derives G(call L[i;x]e)):derives G(state E L i e).
Proof. eapply(introduce _ _ _ _ _ _ (fields[T;x]Var)).
 - intros [|[|j]] h;try lia.
   + eapply transitive;[eapply ArithmeticCallBounds.forget_successor;exact(and_left _ _ _ H)|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive;[exact X|apply ArithmeticAdditionCancellation.extend_right].
 - change (derives G(call(current_code E L)[T;x;i]e));rewrite current_exact.
   apply and_intro;[exact X|apply and_intro;assumption].
Qed.
Definition read_state G E L i e Z (H:derives G(state E L i e))
 (go:forall J f,mv G J f->forall T x,derives J(current E L T x(rn f i)(mapped(rn f)e))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(eliminate _ _ _ _ _ _ _ H);intros J f m a _ P.
 change (derives J(call(current_code E L)[a 0;a 1;rn f i](mapped(rn f)e))) in P.
 rewrite current_exact in P;exact(go _ _ m _ _ P). Qed.
Definition start E L G (e:env) (B:derives G(Le(e 2)(e 1)))(A:derives G(call L[Zero;e 2]e)):
 derives G(state E L Zero e).
Proof. eapply write_state;[exact B|apply seed_tape,B|exact A]. Qed.
Definition step_rule F E L:=forall G (e:env) i x Z,
 derives G(call F []e)->derives G(Le(Succ i)(e 0))->derives G(call L[i;x]e)->
 (forall J f,mv G J f->forall y,derives J(Le y(rn f(e 1)))->derives J(call E[rn f i;rn f x;y](mapped(rn f)e))->
 derives J(call L[Succ(rn f i);y](mapped(rn f)e))->derives J(rename_formula f Z))->derives G Z.
Lemma step G F E L i e (go:step_rule F E L)(F0:derives G(call F []e))(I:derives G(Le(Succ i)(e 0)))
 (P:derives G(state E L i e)):derives G(state E L(Succ i)e).
Proof.
 eapply(read_state _ _ _ _ _ _ P);intros J f m T x Q;rewrite state_ren.
 pose proof(m _ F0)as fr;rewrite call_ren in fr.
 eapply(go _ (mapped(rn f)e)(rn f i)x _ fr (m _ I) (and_right _ _ _ (and_right _ _ _ Q))).
 intros K g v y B row live;rewrite state_ren.
 pose proof(v _ (and_left _ _ _ Q))as X.
 pose proof(v _ (and_left _ _ _ (and_right _ _ _ Q)))as H;unfold intact in H;cbn [rename_formula] in H;
 rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename,rows_ren in H.
 eapply write_state;[exact B|eapply advance;[exact H|exact X|exact B|exact row]|exact live].
Qed.
Definition point E L (e:env):=Imp(Le(Var 0)(shift_term(e 0)))(state E L(Var 0)(mapped shift_term e)).
Lemma point_inst E L e i:inst i(point E L e)=Imp(Le i(e 0))(state E L i e).
Proof. unfold point,inst;cbn [subst_formula];rewrite state_sub,instantiate_shift_term;f_equal.
 apply state_ext;intro;apply instantiate_shift_term. Qed.
Lemma run G F E L e (BE:bounded E)(BL:bounded L)(go:step_rule F E L)(fr:derives G(call F []e))
 (B:derives G(Le(e 2)(e 1)))(origin:derives G(call L[Zero;e 2]e)):derives G(state E L(e 0)e).
Proof.
 assert(A:derives G(All(point E L e))).
 { apply induct.
   - apply bounded_imp;[constructor|apply state_small;assumption].
   - rewrite point_inst;apply imp_intro,under;apply start;assumption.
   - apply all_intro,imp_intro,imp_intro.
     unfold point at 1;cbn [subst_formula];rewrite state_sub.
     rewrite (state_ext E L _ (mapped (st next_subst)(mapped shift_term e)) (mapped shift_term e)) by (intro;apply ArithmeticOrderDeductions.next_shift).
     pose proof(renaming _ _ S fr)as F0;rewrite call_ren in F0.
     eapply(step _ F _ _ (Var 0)(mapped shift_term e) go);[do 2 apply under;exact F0| |].
     + eapply ArithmeticFiniteChoiceConstruction.same_formula;[apply here|].
       cbn [subst_term next_subst];rewrite ArithmeticOrderDeductions.next_shift;reflexivity.
     + eapply imp_elim;[apply under,here|]. eapply ArithmeticCallBounds.forget_successor.
       eapply ArithmeticFiniteChoiceConstruction.same_formula;[apply here|].
       cbn [subst_term next_subst];rewrite ArithmeticOrderDeductions.next_shift;reflexivity. }
 pose proof(all_elim _ _ (e 0) A)as R;rewrite point_inst in R;eapply imp_elim;[exact R|apply reflexive].
Qed.
