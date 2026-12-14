(** Bounded induction reads the already-written tape. A local rule sees
    one decoded physical pass and the property of its actual input digit. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerRowSyntax ArithmeticSourceModelWitnesses
 ArithmeticFiniteChoiceConstruction ArithmeticFormulaSubstitution ArithmeticCallBounds ArithmeticDigitSubstitution ArithmeticInductionSyntax.
From ManuscriptPassRounds Require Export RoundReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition global F (e p:env):=RoundLogic.call F(front 14 e)p.
Definition property A (e p:env)i x:=RoundLogic.call A([i;x]++front 14 e)p.
Lemma front_map k e f:map f(front k e)=front k(mapped f e).
Proof. unfold front;rewrite map_map;reflexivity. Qed.
Lemma global_ren F e p f:rename_formula f(global F e p)=global F(mapped(rn f)e)(mapped(rn f)p).
Proof. unfold global;rewrite call_ren,front_map;reflexivity. Qed.
Lemma prop_ren A e p i x f:rename_formula f(property A e p i x)=property A(mapped(rn f)e)(mapped(rn f)p)(rn f i)(rn f x).
Proof. unfold property;rewrite call_ren,map_app,front_map;reflexivity. Qed.
Lemma prop_value G A e p i x y (E:derives G(Eq x y))(H:derives G(property A e p i x)):derives G(property A e p i y).
Proof.
 pose(B:=property A(mapped shift_term e)(mapped shift_term p)(shift_term i)(Var 0)).
 assert(act:forall t,inst t B=property A e p i t).
 { intro t;unfold inst,B,property;rewrite call_sub,map_app,front_map;cbn [map subst_term replace_zero];rewrite instantiate_shift_term.
   unfold front;rewrite(map_ext (mapped(st(replace_zero t))(mapped shift_term e)) e)
    by (intro;apply instantiate_shift_term).
   apply call_ext;intro;apply instantiate_shift_term. }
 pose proof(eq_subst G x y B)as X;rewrite !act in X;exact(X E H).
Qed.
Definition entry A x i T V (u:env):=And(digit T(Succ V)i x)(RoundLogic.call A[i;x]u).
Definition entry_code A:=entry A(Var 0)(Var 1)(Var 2)(Var 3)(tailvars 4).
Definition state A e p T i:=locals 1(e 1)(entry_code A)([i;T;e 1]++front 14 e)p.
Lemma entry_exact A x i T V e p:RoundLogic.call(entry_code A)([x;i;T;V]++front 14 e)p=
 And(digit T(Succ V)i x)(property A e p i x).
Proof. unfold RoundLogic.call at 1;unfold entry_code,entry;cbn [subst_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,call_sub.
 f_equal;unfold RoundLogic.call,property;apply ArithmeticFormulaSubstitution.subst_formula_ext;intros [|[|j]];reflexivity. Qed.
Lemma state_intro G A e p T i x (B:derives G(Le x(e 1)))(D:derives G(digit T(Succ(e 1))i x))
 (P:derives G(property A e p i x)):derives G(state A e p T i).
Proof. apply(introduce _ 1 _ (entry_code A) _ _ (fun _=>x));[intros;exact B|].
 change (derives G(RoundLogic.call(entry_code A)([x;i;T;e 1]++front 14 e)p));rewrite entry_exact;apply and_intro;assumption. Qed.
Lemma state_ren A e p T i f:rename_formula f(state A e p T i)=state A(mapped(rn f)e)(mapped(rn f)p)(rn f T)(rn f i).
Proof. unfold state;rewrite locals_ren,map_app,front_map;reflexivity. Qed.
Lemma state_sub A e p T i f:subst_formula f(state A e p T i)=state A(mapped(st f)e)(mapped(st f)p)(st f T)(st f i).
Proof. unfold state;rewrite locals_sub,map_app,front_map;reflexivity. Qed.
Lemma state_ext A e g p q T i (H:forall j,e j=g j)(K:forall j,p j=q j):state A e p T i=state A g q T i.
Proof. unfold state;rewrite H;unfold front;rewrite(map_ext e g H);unfold locals;f_equal;apply call_ext;intro j;unfold mapped;rewrite K;reflexivity. Qed.
Lemma read G A e p T i x (H:derives G(state A e p T i))(D:derives G(digit T(Succ(e 1))i x)):derives G(property A e p i x).
Proof. eapply(eliminate _ 1 _ (entry_code A) _ _ _ H);intros J f m a B P;rewrite prop_ren.
 rewrite map_app,front_map in P.
 change (derives J(RoundLogic.call(entry_code A)([a 0;rn f i;rn f T;(mapped(rn f)e) 1]++front 14(mapped(rn f)e))(mapped(rn f)p))) in P.
 rewrite entry_exact in P. pose proof(m _ D)as dx;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in dx.
 exact(prop_value _ _ _ _ _ _ _ (ArithmeticTowerRowSyntax.digit_unique _ _ _ _ _ _ (and_left _ _ _ P) dx)(and_right _ _ _ P)).
Qed.
Definition local_rule F A:=forall G e p i x y,derives G(global F e p)->derives G(Le(Succ i)(e 0))->
 derives G(edge e i x y)->derives G(property A e p i x)->derives G(property A e p(Succ i)y).
Lemma written_step G F A e p T i endx (rule:local_rule F A)(given:derives G(global F e p))
 (written:derives G(intact edge_code T(e 1)(e 2)(e 0)endx e))(room:derives G(Le(Succ i)(e 0)))
 (H:derives G(state A e p T i)):derives G(state A e p T(Succ i)).
Proof. eapply(read_line _ _ _ _ _ _ _ (round_at _ _ _ _ _ _ written room));intros J f m x y X Y D;rewrite state_ren.
 pose proof(m _ given)as F0;rewrite global_ren in F0. pose proof(m _ H)as h;rewrite state_ren in h.
 pose proof(and_right _ _ _ (and_right _ _ _ D))as edge0;rewrite edge_call in edge0.
 eapply state_intro;[exact Y|exact(and_left _ _ _ (and_right _ _ _ D))|].
 eapply rule;[exact F0|exact(m _ room)|exact edge0|exact(read _ _ _ _ _ _ _ h (and_left _ _ _ D))].
Qed.
Lemma intact_ren E T V s n x e f:rename_formula f(intact E T V s n x e)=intact E(rn f T)(rn f V)(rn f s)(rn f n)(rn f x)(mapped(rn f)e).
Proof. unfold intact;cbn [rename_formula];rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename,rows_ren;reflexivity. Qed.
Definition point A (e p:env) T:=Imp(Le(Var 0)(shift_term(e 0)))(state A(mapped shift_term e)(mapped shift_term p)(shift_term T)(Var 0)).
Lemma point_inst A e p T i:inst i(point A e p T)=Imp(Le i(e 0))(state A e p T i).
Proof. unfold inst,point;cbn [subst_formula];rewrite state_sub,!instantiate_shift_term;f_equal;apply state_ext;intro;apply instantiate_shift_term. Qed.
Theorem run G F A e p T x (BA:bounded A)(rule:local_rule F A)(given:derives G(global F e p))
 (written:derives G(intact edge_code T(e 1)(e 2)(e 0)x e))(seed:derives G(Le(e 2)(e 1)))
 (start:derives G(property A e p Zero(e 2))):derives G(property A e p(e 0)x).
Proof.
 assert(all:derives G(All(point A e p T))).
 { apply induct.
   - apply bounded_imp;[constructor|apply locals_bounded,bounded_and;[apply ArithmeticBoundedDigits.digit_bounded|apply call_bounded,BA]].
   - rewrite point_inst;apply imp_intro,under;eapply state_intro;[exact seed|exact(and_left _ _ _ (and_right _ _ _ written))|exact start].
   - apply all_intro,imp_intro,imp_intro. unfold point at 1;cbn [subst_formula];rewrite state_sub,(ArithmeticOrderDeductions.next_shift T).
     rewrite(state_ext A (mapped(st next_subst)(mapped shift_term e))(mapped shift_term e)
       (mapped(st next_subst)(mapped shift_term p))(mapped shift_term p)) by (intro;apply ArithmeticOrderDeductions.next_shift).
     pose proof(renaming _ _ S given)as f;rewrite global_ren in f. pose proof(renaming _ _ S written)as w;rewrite intact_ren in w.
     eapply(written_step _ F _ (mapped shift_term e)(mapped shift_term p)(shift_term T)(Var 0)(shift_term x)rule);
     [do 2 apply under;exact f|do 2 apply under;exact w| |].
     + eapply ArithmeticFiniteChoiceConstruction.same_formula;[apply here|cbn [subst_term next_subst];rewrite ArithmeticOrderDeductions.next_shift;reflexivity].
     + eapply imp_elim;[apply under,here|]. eapply ArithmeticCallBounds.forget_successor.
       eapply ArithmeticFiniteChoiceConstruction.same_formula;[apply here|cbn [subst_term next_subst];rewrite ArithmeticOrderDeductions.next_shift;reflexivity]. }
 pose proof(all_elim _ _ (e 0)all)as h;rewrite point_inst in h.
 exact(read _ A e p T(e 0)x (imp_elim _ _ _ h (reflexive _ _))(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ written)))).
Qed.
Print Assumptions run.
