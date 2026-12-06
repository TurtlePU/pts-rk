(** Compare the existing arithmetic matrix of the classifier with its
    functional R semantics, over the same relational EA model. *)
From Stdlib Require Import Setoid Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Pi1Reflection Require DiagramMatrix GuardedDiagram.
From Pi1Limits Require Export FiniteCostReadModel.
From Pi1Limits Require FirstOrderModel.
From FiniteReflection Require Reading.
Import DiagramMatrix.F.
Unset Implicit Arguments.

Definition no_vars (_:Fin 0):Hw.Syntax.term:=Hw.Theories.zero.
Definition slots:=DiagramMatrix.lift(DiagramMatrix.lift(DiagramMatrix.lift no_vars)).
Definition denial g p:=Hw.Syntax.Not(DiagramMatrix.fm no_vars(Reading.close g p)).

Section Matrix.
Context {M:ea_rel_structure}(hm:er_model M).
Let A:=er_model_algebra M hm.
Local Abbreviation E:=(@expr M).
Local Abbreviation val:=(FirstOrderModel.term_at(arithmetic(M:=M))).
Local Abbreviation holds:=(FirstOrderModel.formula_at(arithmetic(M:=M))).
Definition aligned {n}(r:Fin n->E)(v:Fin n->Hw.Syntax.term) rho:=
 forall i y,eval(r i)y <-> er_term_denote M rho(v i)y.

Lemma extend_alignment n (r:Fin n->E) v rho x u (eq:eval x u)(env:aligned r v rho):
 aligned(FirstOrderModel.extend arithmetic r x)(DiagramMatrix.lift v)(er_extend M u rho).
Proof.
 intros i y;dependent elimination i;cbn [FirstOrderModel.extend DiagramMatrix.lift fin_match].
 - exact(literal_value hm x u eq y).
 - rewrite er_term_denote_ren by exact A;apply env.
Qed.

Lemma term_read n (t:term n) r v rho (env:aligned r v rho):
 forall y,eval(val r t)y <-> er_term_denote M rho(DiagramMatrix.tm v t)y.
Proof.
 induction t;intro y;cbn [FirstOrderModel.term_at DiagramMatrix.tm];[apply env|reflexivity|..].
 - change ((exists a,eval(val r t)a /\ er_successor M a y) <->
           (exists a,er_term_denote M rho(DiagramMatrix.tm v t)a /\ er_successor M a y)).
   now setoid_rewrite IHt.
 - cbn [arithmetic FirstOrderModel.plus plus eval Hw.Theories.add er_term_denote].
   setoid_rewrite IHt1;now setoid_rewrite IHt2.
 - cbn [arithmetic FirstOrderModel.times times eval Hw.Theories.mul er_term_denote].
   setoid_rewrite IHt1;now setoid_rewrite IHt2.
Qed.

Lemma agreement n (p:formula n):forall r v rho,aligned r v rho ->
 holds r p <-> GuardedDiagram.truth M v rho p.
Proof.
 induction p;intros r v rho env;cbn [FirstOrderModel.formula_at GuardedDiagram.truth].
 - destruct(total hm(val r t))as [x ex],(total hm(val r t0))as [y ey].
   rewrite(values hm _ _ _ _ ex ey);symmetry;apply(er_eq_values M A rho _ _ x y);
     apply(term_read _ _ _ _ _ env);assumption.
 - destruct(total hm(val r t))as [x ex],(total hm(val r t0))as [y ey].
   rewrite(orders hm _ _ _ _ ex ey);symmetry;apply(er_le_values M A rho _ _ x y);
     apply(term_read _ _ _ _ _ env);assumption.
 - reflexivity.
 - now rewrite (IHp1 _ _ _ env),(IHp2 _ _ _ env).
 - now rewrite (IHp1 _ _ _ env),(IHp2 _ _ _ env).
 - now rewrite (IHp1 _ _ _ env),(IHp2 _ _ _ env).
 - split;intros all x.
   + apply(proj1(IHp _ _ _ (extend_alignment _ _ _ _ (lit x)x(er_eq_refl M A x)env))),all.
   + destruct(total hm x)as [u eu];apply(proj2(IHp _ _ _ (extend_alignment _ _ _ _ x u eu env))),all.
 - split;intros [x ex].
   + destruct(total hm x)as [u eu];exists u;apply(proj1(IHp _ _ _ (extend_alignment _ _ _ _ x u eu env))),ex.
   + exists(lit x);apply(proj2(IHp _ _ _ (extend_alignment _ _ _ _ (lit x)x(er_eq_refl M A x)env))),ex.
Qed.

Lemma at_registers (classic:h_classical) top per data g p rho
 (hit:signed(M:=M)(lit top)(lit per)(lit data)g p):
 let c:=er_extend M data(er_extend M per(er_extend M top rho)) in
 er_formula_denote M c(DiagramMatrix.fm slots(Reading.test vtop vper vdata zero g)) /\
 ~er_formula_denote M c(DiagramMatrix.fm slots(Reading.read vtop vper vdata zero p)).
Proof.
 intro c;assert(env:aligned(frame(lit top)(lit per)(lit data))slots c).
 { apply extend_alignment;[apply er_eq_refl,A|];apply extend_alignment;[apply er_eq_refl,A|].
   apply extend_alignment;[apply er_eq_refl,A|];intros i;dependent elimination i. }
 unfold signed in hit;rewrite !(GuardedDiagram.faithful M classic hm) by auto using DiagramMatrix.test,DiagramMatrix.read.
 now rewrite <-!(agreement _ _ _ _ _ env).
Qed.

Lemma reject (classic:h_classical) top per data g p rho (hit:signed(M:=M)(lit top)(lit per)(lit data)g p):
 er_formula_denote M rho(denial g p).
Proof.
 destruct(at_registers classic top per data g p rho hit)as [guard fail].
 intro all;exact(fail(all top per data guard)).
Qed.
End Matrix.
Print Assumptions agreement.
Print Assumptions reject.
