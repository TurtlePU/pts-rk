(** Structural induction on either of the two formation opcodes or the two
    witness opcodes. The parameter predicate and result are bounded EA syntax.
    Each recursive use requests a real row at a strictly smaller physical code. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export Views.
From PTSrk.SelfConsistency Require Import ArithmeticFiniteChoiceSyntax ArithmeticArgumentPruning ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition globals s (e:env):=ArithmeticPositiveClosureSyntax.least
 (operator(table s)(shift_term(e 0))(shift_term(e 2))(shift_term(e 3)))(e 1)(Succ(e 0)).
Definition key (s formation:bool) xs :=nth (if formation then 0 else if s then 4 else 1) xs Zero.
Definition args n (v:env):=map v(seq 0 n).
Definition result (T:bool->formula) b e xs:=subst_formula(with_fields xs e)(T b).
Definition task s form T t (e:env) d xs:=Imp (fact(e 1)(Succ(e 0))(op form t)xs)
 (Imp (Eq (key s form xs) d) (result T t e xs)).
Definition schema s form T t:=let n:=count s form in
 task s form T t (fun i=>Var(n+1+i)) (Var n) (args n Var).
Lemma fields_sub xs e f A:subst_formula f(subst_formula(with_fields xs e) A)=
 subst_formula(with_fields(map(subst_term f)xs)(fun i=>subst_term f(e i))) A.
Proof. rewrite ArithmeticSubstitutionComposition.formula_comp;apply ArithmeticFormulaSubstitution.subst_formula_ext;
 induction xs;intros [|i];cbn [with_fields map BoundedWalk.bind];auto. Qed.
Lemma key_ren s b xs f:rn f(key s b xs)=key s b(map(rn f)xs).
Proof. symmetry;apply ArithmeticArgumentPruning.nth_rename. Qed.
Lemma key_sub s b xs f:subst_term f(key s b xs)=key s b(map(subst_term f)xs).
Proof. unfold key;set (n:=if b then 0 else if s then 4 else 1);clearbody n;revert xs;
 induction n;intros [|x xs];cbn [nth map];first[reflexivity|apply IHn]. Qed.
Lemma task_sub s b T t e d xs f:subst_formula f(task s b T t e d xs)=
 task s b T t (fun i=>subst_term f(e i))(subst_term f d)(map(subst_term f)xs).
Proof. unfold task,result;cbn [subst_formula];rewrite fact_subst,fields_sub,key_sub;reflexivity. Qed.
Lemma matrix s b T t e d v:BoundedWalk.instance(count s b)(schema s b T)t e d v=
 task s b T t e d (args(count s b)v).
Proof.
 unfold BoundedWalk.instance,schema;rewrite task_sub.
 destruct s,b;unfold args;cbn [count seq map join Nat.ltb Nat.leb subst_term BoundedWalk.bind Nat.sub Nat.add];
 unfold task,result;repeat f_equal;try apply ArithmeticFormulaSubstitution.subst_formula_ext;
 intro i;do 6 (try destruct i as [|i];try reflexivity);reflexivity.
Qed.
Lemma small s b T (H:forall t,bounded(T t)):forall t,bounded(schema s b T t).
Proof. intro t;apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply ArithmeticFiniteSetActions.substitution_bounded,H]]. Qed.
Definition history s b T:=past(both(count s b)(schema s b T)).
Lemma reargs n xs (L:length xs=n):args n(fun i=>nth i xs Zero)=xs.
Proof. subst n;unfold args;apply nth_ext with (d:=Zero)(d':=Zero);[rewrite length_map,length_seq;reflexivity|].
 intros i l;rewrite length_map,length_seq in l.
 rewrite <-(@nth_nth_nth_map term xs i Zero (seq 0 (length xs)) 0) by (left;rewrite length_seq;lia).
 rewrite seq_nth by lia;reflexivity.
Qed.
Lemma actual G s b T t e d xs (L:length xs=count s b)
 (I:derives G(at_index(both(count s b)(schema s b T))e d))
 (P:derives G(fact(e 1)(Succ(e 0))(op b t)xs))(E:derives G(Eq(key s b xs)d)):
 derives G(result T t e xs).
Proof.
 set(v:=fun i=>nth i xs Zero).
 assert(room:forall i,i<count s b->derives G(Le(v i)(e 0))) by
 (intros;apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ i P)).
 pose proof(BoundedWalk.read _ _ _ t _ _ v I room) as F;rewrite matrix in F;unfold v in F;rewrite reargs in F by exact L.
 exact(imp_elim _ _ _ (imp_elim _ _ _ F P) E).
Qed.
Definition prior_rows G s b T e d:=forall J f t xs,mv G J f->length xs=count s b->
 derives J(Le(Succ(key s b xs))(rn f d))->derives J(fact(rn f(e 1))(Succ(rn f(e 0)))(op b t)xs)->
 derives J(result T t (act f e)xs).
Lemma call_prior G s b T e d (I:derives G(history s b T e d)):prior_rows G s b T e d.
Proof.
 intros J f t xs move L lt P;pose proof(move _ I) as F;unfold history in F;rewrite past_ren in F.
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ F lt) as row;rewrite prop_inst in row.
 exact(actual _ _ _ _ t _ _ _ L row P (eq_reflexivity _ _)).
Qed.
Definition cases s b A T:=forall t k,In k(group b t)->forall G e,
 derives G(subst_formula e A)->premises G(e 0)(e 1)(pick s k)->
 derives G(fact(e 1)(Succ(e 0))(op b t)(snd(head_at s k Var)))->
 prior_rows G s b T e (key s b(snd(head_at s k Var)))->
 derives G(result T t e (snd(head_at s k Var))).
Definition law s A:=And(globals s Var) A.
Lemma assumptions s A e:subst_formula e (law s A)=And(globals s e)(subst_formula e A).
Proof. unfold law,globals;cbn [subst_formula];rewrite ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Section Walk.
Variables (s b:bool)(A:formula)(T:bool->formula).
Hypothesis bounded_result:forall t,bounded(T t).
Hypothesis branch:cases s b A T.
Definition goal t xs e:=Imp(history s b T e (key s b xs))(result T t e xs).
Definition target t:=goal t (args(count s b)Var)(fun i=>Var(count s b+i)).
Lemma past_sub e d f:subst_formula f(history s b T e d)=history s b T (fun i=>subst_term f(e i))(subst_term f d).
Proof.
 unfold history,past;rewrite ArithmeticFiniteChoiceSyntax.before_subst;unfold prop,at_index;f_equal.
 rewrite ArithmeticSubstitutionComposition.formula_comp;apply ArithmeticFormulaSubstitution.subst_formula_ext.
 intros [|i];[reflexivity|apply ArithmeticDigitSubstitution.lift_shift].
Qed.
Lemma target_at t xs e (L:length xs=count s b):subst_formula(with_fields xs e)(target t)=goal t xs e.
Proof.
 unfold target,goal,result;cbn [subst_formula];rewrite past_sub,fields_sub,key_sub.
 destruct s,b;cbn [count] in L|-*;
 repeat (destruct xs as [|? xs];[discriminate|cbn [length] in L];injection L as L);
 destruct xs;try discriminate;reflexivity.
Qed.
Lemma advance G e d t (M:derives G(subst_formula e(law s A))) (I:derives G(history s b T e d)):
 derives G(BoundedWalk.instance(count s b)(schema s b T)t e d Var).
Proof.
 rewrite assumptions in M;rewrite matrix;apply imp_intro,imp_intro.
 set(xs:=args(count s b)Var).
 match goal with |- derives (?E::?D::?C) _=>pose proof(here (D::C) E) as Key;pose proof(under _ E _ (here C D)) as Row end.
 assert (L:length xs=count s b) by (unfold xs,args;rewrite length_map,length_seq;reflexivity).
 match goal with |-derives ?J _=>assert (at_key:derives J (history s b T e (key s b xs))) end.
 { unfold history,past;pose proof(eq_subst (Eq (key s b xs) d::fact(e 1)(Succ(e 0))(op b t)xs::G) d (key s b xs)
   (ArithmeticInductionSyntax.before (ArithmeticInductionSyntax.insert(prop(both(count s b)(schema s b T))e))(Var 0))) as eq.
   unfold inst in eq;rewrite !ArithmeticFiniteChoiceSyntax.before_subst,!ArithmeticInductionSyntax.inst_insert_term in eq.
   apply eq;[apply ArithmeticEquality.symmetry;exact Key|apply under,under;exact I]. }
 eapply imp_elim;[|exact at_key]. fold xs.
 match goal with |-derives ?J _=>change (derives J (goal t xs e)) end;rewrite <-(target_at t xs e L).
 eapply(analyze _ _ _ _ _ s b t _ _ _ ltac:(do 2 apply under;exact(and_left _ _ _ M)) Row L).
 - intros k inc J f move C Physical;rewrite target_at by (destruct b,t;cases_in inc;destruct s;reflexivity).
   apply imp_intro;apply(branch t k inc).
   + apply under;pose proof(move _ (under _ _ _ (under _ _ _ (and_right _ _ _ M)))) as moved;
       rewrite ArithmeticFormulaActions.rename_subst_formula in moved;exact moved.
   + intros i o ys hit;apply under;exact(C i o ys hit).
   + apply under,Physical.
   + apply call_prior,here.
Qed.
Theorem run G e t xs (L:length xs=count s b)(M:derives G(globals s e))(H:derives G(subst_formula e A))
 (P:derives G(fact(e 1)(Succ(e 0))(op b t)xs)):derives G(result T t e xs).
Proof.
 assert (ready:derives G(subst_formula e(law s A))) by (rewrite assumptions;apply and_intro;assumption).
 pose proof(BoundedWalk.all _ _ _ (small s b T bounded_result) advance G e ready) as all0.
 pose proof(all_elim _ _ (key s b xs) all0) as F;rewrite prop_inst in F.
 exact(actual _ _ _ _ _ _ _ _ L F P (eq_reflexivity _ _)).
Qed.
End Walk.
Lemma here_prior G s b T e d t xs (I:prior_rows G s b T e d) (L:length xs=count s b)
 (lt:derives G(Le(Succ(key s b xs))d)) (P:derives G(fact(e 1)(Succ(e 0))(op b t)xs)):
 derives G(result T t e xs).
Proof.
 pose (idn:=fun x:nat=>x).
 assert (move:mv G G idn) by (intros Z D;unfold idn;rewrite ArithmeticInductionSyntax.rename_identity;exact D).
 assert (eqt:forall x,rn idn x=x) by apply ArithmeticClauseRenaming.term_identity.
 pose proof(I G idn t xs move L ltac:(rewrite eqt;exact lt) ltac:(rewrite !eqt;exact P)) as H.
 unfold result in *;refine(eq_rect _ (derives G) H _ _);apply ArithmeticFormulaSubstitution.subst_formula_ext.
 clear -e idn eqt;induction xs;intros [|i];cbn [with_fields BoundedWalk.bind act];first[reflexivity|apply eqt|apply IHxs;assumption].
Qed.
