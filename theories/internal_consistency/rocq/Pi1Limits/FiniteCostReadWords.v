(** Invariant for the actual radix push used in Reading.read.  The successor
    bound reserves exactly one more digit at each object quantifier. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Setoid Ring Lia.
From Hw Require Export EANativeFieldSemantics EANativeCodingSyntax EANativeFields EANativePredecessor EAAckermannModelCarrier
 EAAckermannNumerals EAAckermannModel HRelationalSemantics.
From Pi1Limits Require Export FiniteCostPackLookup.
From Pi1Limits Require FiniteCostRows.
Import ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.

Section Words.
Context {M:ea_rel_structure}(classic:h_classical)(hm:er_model M).
Let A:=er_model_algebra M hm.
Local Abbreviation E:=(@expr M).
Local Abbreviation next:=(@unary M 0%nat).
Add Ring digit_ring : (semiring classic hm).
Lemma literal_value (a:E)v (vok:eval a v):a==lit v.
Proof. exact(proj2(values hm a(lit v)v v vok(er_eq_refl M A v))(er_eq_refl M A v)). Qed.
Lemma literal_le u v:lit u<=lit v <-> er_order M u v.
Proof. apply orders;try assumption;apply er_eq_refl,A. Qed.

Variables (c D n width:er_carrier M)(z:eah_carrier M D).
Let H:=eah_structure M c D n D D z.
Variable slots:nat.
Definition state d (w:E)(tau:er_valuation H):=
 next w<=words d(lit D) /\ exists v,eval w v /\
 FiniteCostRows.digits M D width slots v tau /\
 forall i,(d<=i)%nat -> er_zero M(eah_value M D(tau i)).
Lemma start (hz:er_zero M(eah_value M D z)):state O 0(fun _=>z).
Proof.
 split;[apply refl;assumption|]. exists(eah_value M D z);split;[exact hz|split;[|auto]].
 intros j _ i _;destruct(ean_field_total M classic hm (eah_value M D z) width i)as [r [small row]].
 pose proof(proj1(erb_order_zero M(ean_model_base_laws M classic hm)_ _ hz)small)as eqr.
 exact(proj1(ean_field_proper M classic A _ _ _ _ _ _ _ _
   (er_eq_refl M A _)(er_eq_refl M A _)(er_eq_refl M A _)eqr)row).
Qed.

Variable top:E.
Hypothesis base:next top==lit D.
Lemma inside x i (xi:eval x i):x<=top <-> ~er_order M D i.
Proof.
 pose proof(literal_value _ _ xi)as eqx.
 split.
 - intros small bad;apply(succ_not classic hm top);setoid_rewrite base.
   exact(trans classic hm _ _ _ (proj2(literal_le _ _)bad) (proj1(below_proper M x(lit i)eqx top top ltac:(reflexivity))small)).
 - intro small;destruct(le_total classic hm x top)as [ok|op];[exact ok|].
   destruct(discrete classic hm top x op)as [eq|ge];[apply eqle;try assumption;now symmetry|].
   exfalso;apply small,(proj1(literal_le _ _));now setoid_rewrite <-base;setoid_rewrite <-eqx.
Qed.
Lemma radix_positive:1<=lit D.
Proof. setoid_rewrite <-base;apply next_pos;assumption. Qed.
Lemma room d s (lo:(d<=s)%nat):words d(lit D)<=words s(lit D).
Proof.
 induction lo;[apply refl;assumption|].
 eapply trans;try eassumption;cbn [words];setoid_rewrite(times_comm classic hm (lit D) _);apply mul_lower;try assumption;apply radix_positive.
Qed.
Lemma push d w tau (x:E)(v:eah_carrier M D)(xv:eval x(eah_value M D v))
 (radix:er_exponent M width D)(old:state d w tau):
 state (S d)(x+w*next top)(er_extend H v tau).
Proof.
 destruct old as [size [u [wu [fields tail]]]].
 pose proof(proj2(inside _ _ xv)(eah_value_bound M D v))as small.
 split.
 - cbn [words];setoid_replace (lit D*words d(lit D)) with (next top*words d(lit D)) by (now setoid_rewrite base).
   setoid_rewrite(succ_plus hm (x+w*next top)).
   setoid_replace (x+w*next top+1) with ((x+1)+w*next top) by ring.
   eapply(trans classic hm)with(b:=next top+w*next top).
   + apply add_mono;try assumption;[setoid_rewrite <-(succ_plus hm x);apply(proj2(successor_order classic hm _ _)),small|apply refl;assumption].
   + setoid_replace (next top+w*next top) with (next top*(w+1))by ring.
     apply mul_mono;try assumption;[apply refl;assumption|now setoid_rewrite <-(succ_plus hm w)].
 - destruct(ean_prepend_total M hm u width (eah_value M D v))as [p pre].
   exists p;split.
   + assert(value:eval(lit D*w+x)p).
     { destruct pre as [b [q [exp [times add]]]];exists q,(eah_value M D v);split;[|auto].
       exists b,u;split;[exact(er_unary_unique M A 1 width D b radix exp)|auto]. }
     assert(same:x+w*next top==lit D*w+x)by(setoid_rewrite base;ring).
     exact(proj2(same p)value).
   + assert(fits:enc_exp_fits M (eah_value M D v)width).
     { intros b exp bad;apply(eah_value_bound M D v).
       exact(proj2(er_order_proper M A D b _ _ (er_unary_unique M A 1 width D b radix exp)(er_eq_refl M A _))bad). }
     split.
     * intros [|j] hit i idx.
       -- exact(ean_prepend_first M classic hm u width _ p i idx fits pre).
       -- destruct idx as [jv [index sj]];exact(ean_prepend_field M classic hm u width _ p jv i _ sj fits pre (fields j ltac:(lia)jv index)).
     * intros [|j] len;[lia|apply tail;lia].
Qed.
End Words.
Print Assumptions start.
Print Assumptions push.
