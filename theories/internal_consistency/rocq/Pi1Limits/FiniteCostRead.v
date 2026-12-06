(** H truth and the literal bounded R interpretation at every node of
    the fixed formula/guard, including nonstandard quantifier ranges. *)
From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec Lists.List Setoid Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From FiniteReflection Require Reading Inference.
From ModelTruth Require Table.
From ModelData Require Lookup.
From Pi1Limits Require Export FiniteCostReadWords.
From Pi1Limits Require DiagramReplay FiniteCostEA FiniteCostRows FirstOrderModel.
Import FirstOrder FunctionalSyntax ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.

Section Fold.
Context {M:ea_rel_structure}.
Local Abbreviation E:=(@expr M).
Definition entry (c b w:E) p:=divides(factor c(address(id p)w))b.
Fixpoint answer (top c b w:E) p:Prop:=match p with
 | Hw.Syntax.Not q=>~answer top c b w q
 | Hw.Syntax.Imp a q=>answer top c b w a -> answer top c b w q
 | Hw.Syntax.All q=>forall x:E,x<=top -> answer top c b (x+w*unary 0%nat top)q
 | a=>entry c b w a end.
Fixpoint admit_guard (top c b w:E) g:Prop:=match g with
 | Reading.leaf p=>answer top c b w p
 | Reading.fork a b'=>admit_guard top c b w a /\ admit_guard top c b w b'
 | Reading.bind q=>forall x:E,x<=top -> admit_guard top c b (x+w*unary 0%nat top)q end.

Local Abbreviation val:=(@FirstOrderModel.term_at (arithmetic(M:=M))).
Local Abbreviation holds:=(@FirstOrderModel.formula_at (arithmetic(M:=M))).
Context (classic:h_classical)(hm:er_model M).
Lemma literal_read p:forall n (rho:Fin n->E) top c b w,
 holds rho(Reading.read top c b w p) <-> answer(val rho top)(val rho c)(val rho b)(val rho w)p.
Proof.
 induction p;intros m rho top c b w;
 try solve[cbn [Reading.read answer];rewrite literal,numeral_value by assumption;reflexivity].
 - cbn [Reading.read answer FirstOrderModel.formula_at];now rewrite IHp1,IHp2.
 - cbn [Reading.read answer neg FirstOrderModel.formula_at];now rewrite IHp.
 - cbn [Reading.read answer FirstOrderModel.formula_at];apply FirstOrderModel.all_ext;intro x.
   rewrite IHp;unfold Reading.raise,Reading.push;cbn [FirstOrderModel.term_at];rewrite !FirstOrderModel.term_ren;reflexivity.
Qed.
Lemma literal_guard g:forall n (rho:Fin n->E) top c b w,
 holds rho(Reading.test top c b w g) <-> admit_guard(val rho top)(val rho c)(val rho b)(val rho w)g.
Proof.
 induction g;intros;cbn [Reading.test admit_guard FirstOrderModel.formula_at].
 - apply literal_read.
 - now rewrite IHg1,IHg2.
 - apply FirstOrderModel.all_ext;intro x;rewrite IHg;unfold Reading.raise,Reading.push;
   cbn [FirstOrderModel.term_at];rewrite !FirstOrderModel.term_ren;reflexivity.
Qed.

Variables src D n width L per data:er_carrier M.
Variable z:eah_carrier M D.
Let H:=eah_structure M src D n D D z.
Let A:=er_model_algebra M hm.
Variable slots:nat.
Variable xs:list Hw.Syntax.formula.
Variable top:E.
Hypotheses (base:unary 0%nat top==lit D)(radix:er_exponent M width D)
 (len:eval(words slots(lit D))L)(ha:er_algebra H)
 (table:represented src D n z slots xs width L per data).
Local Abbreviation live:=(state src D n width z slots).

Lemma atom p w tau d (inside:In p xs)(depth:(d<=slots)%nat)(st:live d w tau):
 entry(lit per)(lit data)w p <-> er_formula_denote H tau p.
Proof.
 destruct st as [cap [e [wv [digits tail]]]].
 assert(small:w<=lit L).
 { setoid_rewrite <-(literal_value hm _ _ len).
   exact(trans classic hm _ _ _ (next_ge classic hm w)(trans classic hm _ _ _ cap(room classic hm D top base _ _ depth))). }
 assert(lo:er_order M e L)by(apply(proj1(orders hm w (lit L)e L wv(er_eq_refl M A L))),small).
 destruct(table e lo)as [s [[sd zero] read]].
 destruct(total hm(id p))as [i iv];unfold entry.
 setoid_rewrite(literal_value hm _ _ iv);setoid_rewrite(literal_value hm _ _ wv).
 rewrite <-(entry_exact classic hm per data i e),(read p inside i iv).
 apply er_formula_valuation_proper;[exact ha|intro j].
 destruct(lt_dec j slots)as [lt|ge].
 - destruct(eaa_index_value_total M hm j)as [index ix].
   exact(ean_field_unique M classic hm e width index _ _ (sd j lt _ ix)(digits j lt _ ix)).
 - apply(er_zero_unique M A);[apply zero|apply tail];lia.
Qed.
Lemma quantify (Q:E->Prop)(P:eah_carrier M D->Prop)
 (edge:forall x v,eval x(eah_value M D v) -> (Q x <-> P v)):
 (forall x,x<=top -> Q x) <-> forall v,P v.
Proof.
 split.
 - intros all v;set(u:=eah_value M D v);pose(ev:=er_eq_refl M A u).
   exact(proj1(edge(lit u)v ev)(all(lit u)(proj2(inside classic hm D top base (lit u) u ev)(proj2_sig v)))).
 - intros all x bound;destruct(total hm x)as [u uv].
   pose(v:=exist _ u(proj1(inside classic hm D top base _ _ uv)bound):eah_carrier M D).
   exact(proj2(edge x v uv)(all v)).
Qed.

Theorem agrees p:forall d w tau,incl(DiagramReplay.atoms p)xs ->
 (formula_slots d p<=slots)%nat -> live d w tau ->
 (answer top(lit per)(lit data)w p <-> er_formula_denote H tau p).
Proof.
 induction p;intros d w tau sub fit st;cbn [formula_slots]in fit;
 try solve[apply(atom _ _ _ d);[apply sub;left;reflexivity|lia|exact st]].
 - cbn [answer er_formula_denote];rewrite(IHp1 d w tau),(IHp2 d w tau);try reflexivity;try assumption;try lia.
   all:intros q iq;apply sub,in_app_iff;auto.
 - cbn [answer er_formula_denote];now rewrite(IHp d w tau sub fit st).
 - cbn [answer er_formula_denote];apply quantify;intros x v xv;apply(IHp(S d));try assumption.
   exact(push classic hm src D n width z slots top base d w tau x v xv radix st).
Qed.
Theorem guard g:forall d w tau,incl(DiagramReplay.guard_atoms g)xs ->
 (guard_slots d g<=slots)%nat -> live d w tau ->
 (admit_guard top(lit per)(lit data)w g <-> er_formula_denote H tau(FiniteCostEA.guard g)).
Proof.
 induction g;intros d w tau sub fit st;cbn [guard_slots]in fit.
 - apply(agrees _ d);assumption.
 - cbn [admit_guard FiniteCostEA.guard];rewrite(er_and_denote H classic),(IHg1 d w tau),(IHg2 d w tau);
   try reflexivity;try assumption;try lia;intros q iq;apply sub,in_app_iff;auto.
 - cbn [admit_guard FiniteCostEA.guard er_formula_denote];apply quantify;intros x v xv;apply(IHg(S d));try assumption.
   exact(push classic hm src D n width z slots top base d w tau x v xv radix st).
Qed.
End Fold.
Print Assumptions agrees.
Print Assumptions guard.
Print Assumptions literal_read.
Print Assumptions literal_guard.
