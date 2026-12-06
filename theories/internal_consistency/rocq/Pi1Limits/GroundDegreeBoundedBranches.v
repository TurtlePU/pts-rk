(** The actual equality and order handlers in the bounded Good eliminator.
    The large multiplication alternatives use positivity of the other input;
    zero is discharged separately on either side. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRFiniteTables.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRProofs
 DirectRFunctionalBounded DirectRFunctionalAddition DirectRFunctionalMultiplication.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeBoundedRealizer GroundDegreeBoundedPrimitives.
Import ListNotations Codes DirectRKernel.Core Structural NegativeLogic FiniteTables.
Unset Implicit Arguments.

Section Branch.
Context {k:nat} (ctx:Ctx nat k)(env:nat->Term nat k).
Local Abbreviation run := (scoped env).
Local Abbreviation val x := (run(term_of x)).
Definition known x := Typed ctx(val x)(lift_closed Domain) /\ Typed ctx(run(observed x))(GAt(val x)).
Definition atom n (x:object) i := if i<=?n then EqAt(val x)(lift_closed(numeral i))
 else LeAt(lift_closed(numeral(S n)))(val x).
Definition handlers n x:=forall i,i<=S n->Typed ctx(env(32+i))(Neg(atom n x i)).
Lemma num_known i:known(numerical i).
Proof. split;[apply lift_closed_typed,Foundations.numeral_typed|exact(lift_closed_typed ctx _ _ (Foundations.observed_numeral_typed i))]. Qed.
Lemma unary_known x:known x->known(unary x).
Proof. intros [tx hx];split;[exact(FunctionalBounded.successor_formation _ _ tx)|
 exact(successor_observed _ _ _ tx hx)]. Qed.
Lemma binary_known b x y:known x->known y->known(binary b x y).
Proof. intros [tx hx][ty hy];destruct b;split;
 [exact(FunctionalMultiplication.multiplication_formation _ _ _ tx ty)|exact(multiplication_observed _ _ _ _ _ tx ty hx hy)|
 exact(FunctionalAddition.addition_formation _ _ _ tx ty)|exact(addition_observed _ _ _ _ _ tx ty hx hy)]. Qed.
Lemma eq_refl_at x:known x->Typed ctx(run(refl x))(EqAt(val x)(val x)).
Proof. intros [tx hx];exact(equality_reflexivity _ _ _ tx hx). Qed.
Lemma eq_sym_at x y p:known x->known y->Typed ctx(run p)(EqAt(val x)(val y))->
 Typed ctx(run(sym x y p))(EqAt(val y)(val x)).
Proof. intros [tx hx][ty hy]hp;exact(symmetric _ _ _ _ _ _ tx ty hx hy hp). Qed.
Lemma eq_trans_at x y z p q:known x->known y->known z->
 Typed ctx(run p)(EqAt(val x)(val y))->Typed ctx(run q)(EqAt(val y)(val z))->
 Typed ctx(run(trans x y z p q))(EqAt(val x)(val z)).
Proof. intros [tx hx][ty hy][tz hz]hp hq;exact(equality_transitivity _ _ _ _ _ _ _ _ _ tx ty tz hx hy hz hp hq). Qed.
Lemma le_trans_at x y z p q:known x->known y->known z->
 Typed ctx(run p)(LeAt(val x)(val y))->Typed ctx(run q)(LeAt(val y)(val z))->
 Typed ctx(run(ord_trans x y z p q))(LeAt(val x)(val z)).
Proof. intros [tx hx][ty hy][tz hz]hp hq;exact(order_transitivity _ _ _ _ _ _ _ _ _ tx ty tz hx hy hz hp hq). Qed.
Lemma transport_at x u y v p q r:known x->known u->known y->known v->
 Typed ctx(run p)(EqAt(val x)(val u))->Typed ctx(run q)(EqAt(val y)(val v))->
 Typed ctx(run r)(LeAt(val x)(val y))->Typed ctx(run(transport_order x u y v p q r))(LeAt(val u)(val v)).
Proof. intros [tx hx][tu hu][ty hy][tv hv]hp hq hr;
 exact(order_congruence _ _ _ _ _ _ _ _ _ _ _ _ tx tu ty tv hx hu hy hv hp hq hr). Qed.
Lemma cong_at b x u y v p q:known x->known u->known y->known v->
 Typed ctx(run p)(EqAt(val x)(val u))->Typed ctx(run q)(EqAt(val y)(val v))->
 Typed ctx(run(congr b x u y v p q))(EqAt(val(binary b x y))(val(binary b u v))).
Proof. intros [tx hx][tu hu][ty hy][tv hv]hp hq;destruct b;
 [exact(multiplication_congruence _ _ _ _ _ _ _ _ _ _ _ tx tu ty tv hx hu hy hv hp hq)|
 exact(addition_congruence _ _ _ _ _ _ _ _ _ _ _ tx tu ty tv hx hu hy hv hp hq)]. Qed.
Lemma le_nums i j:i<=j->Typed ctx(run(ground_order i j))(LeAt(val(numerical i))(val(numerical j))).
Proof. intro le;exact(lift_closed_typed ctx _ _ (Kernel.ground_order_typed i j le)). Qed.
Lemma finite_value b i j:
 Typed ctx(run(closed(if b:bool then Kernel.ground_mul_proof i j else Kernel.ground_add_proof i j)))
 (EqAt(val(binary b(numerical i)(numerical j)))(val(numerical(if b then i*j else i+j)))).
Proof. destruct b;[exact(lift_closed_typed ctx _ _ (Kernel.ground_mul_typed i j))|
 exact(lift_closed_typed ctx _ _ (Kernel.ground_add_typed i j))]. Qed.

Lemma finite_handler n x j:handlers n x ->j<=n->Typed ctx(env(32+j))(Neg(EqAt(val x)(val(numerical j)))).
Proof. intros get le;specialize(get j ltac:(lia));unfold atom in get;rewrite (proj2(Nat.leb_le _ _) le) in get;exact get. Qed.
Lemma last_handler n x:handlers n x ->Typed ctx(env(32+S n))(Neg(LeAt(val(threshold n))(val x))).
Proof. intro get;specialize(get (S n) ltac:(lia));unfold atom in get;rewrite (proj2(Nat.leb_gt (S n) n) ltac:(lia)) in get;exact get. Qed.

Ltac arithmetic_object := lazymatch goal with
 | |- known(numerical _) => apply num_known
 | |- known(threshold _) => apply num_known
 | |- known(binary _ _ _) => apply binary_known;arithmetic_object
 | |- known(unary _) => apply unary_known;arithmetic_object
 | |- known _ => assumption
 end.
Lemma output_typed n x j e:known x->handlers n x->Typed ctx(run e)(EqAt(val x)(val(numerical j)))->
 Typed ctx(run(output n x j e))(lift_closed Bottom).
Proof.
 intros kx hs eqj;unfold output;destruct(j<=?n)eqn:test.
 - exact(arrow_application _ _ _ _ _ (finite_handler _ _ _ hs (proj1(Nat.leb_le _ _)test)) eqj).
 - apply(arrow_application _ _ _ _ _ (last_handler _ _ hs)).
   apply (transport_at (threshold n)(threshold n)(numerical j)x (refl(threshold n))(sym x(numerical j)e)(ground_order(S n)j));try arithmetic_object.
   + exact(eq_refl_at _ (num_known _)).
   + exact(eq_sym_at _ _ _ kx (num_known _) eqj).
   + exact(le_nums _ _ (proj1(Nat.leb_gt _ _)test)).
Qed.
Lemma positive_typed n x i p:i<>0->known x->Typed ctx(run p)(atom n x i)->
 Typed ctx(run(positive n x i p))(LeAt(val(numerical 1))(val x)).
Proof.
 intros nz kx hp;unfold positive,atom in *;destruct(i<=?n).
 - apply (transport_at (numerical 1)(numerical 1)(numerical i)x (refl(numerical 1))(sym x(numerical i)p)(ground_order 1 i));try arithmetic_object.
   + exact(eq_refl_at _ (num_known _)).
   + exact(eq_sym_at _ _ _ kx (num_known _) hp).
   + exact(le_nums 1 i ltac:(lia)).
 - exact(le_trans_at _ _ _ _ _ (num_known 1)(num_known(S n))kx (le_nums 1 (S n) ltac:(lia))hp).
Qed.
Lemma finite_typed n b x y i j p q:known x->known y->handlers n(binary b x y)->
 Typed ctx(run p)(EqAt(val x)(val(numerical i)))->Typed ctx(run q)(EqAt(val y)(val(numerical j)))->
 Typed ctx(run(finite_pair n b x y i j p q))(lift_closed Bottom).
Proof.
 intros kx ky hs ep eq;unfold finite_pair.
 apply (output_typed _ _ _ _ (binary_known b _ _ kx ky) hs).
 apply (eq_trans_at (binary b x y)(binary b(numerical i)(numerical j))(numerical(if b then i*j else i+j)) _ _);try arithmetic_object.
 - exact(cong_at _ _ _ _ _ _ _ kx (num_known i) ky (num_known j) ep eq).
 - apply finite_value.
Qed.
Lemma zero_typed n right x y h:known x->known y->handlers n(binary true x y)->
 Typed ctx(run h)(EqAt(val(if right:bool then y else x))(val(numerical 0)))->
 Typed ctx(run(mixed_zero n right x y h))(lift_closed Bottom).
Proof.
 intros kx ky hs zero;destruct right;cbn [mixed_zero];apply (output_typed n _ 0 _ (binary_known true _ _ kx ky) hs).
 - apply(eq_trans_at (binary true x y)(binary true x(numerical 0))(numerical 0) _ _);try arithmetic_object.
   + exact(cong_at true _ _ _ _ _ _ kx kx ky (num_known 0) (eq_refl_at _ kx)zero).
   + destruct kx as [tx hx];exact(multiplication_zero_right _ _ _ tx hx).
 - apply(eq_trans_at (binary true x y)(binary true(numerical 0)y)(numerical 0) _ _);try arithmetic_object.
   + exact(cong_at true _ _ _ _ _ _ kx (num_known 0) ky ky zero (eq_refl_at _ ky)).
   + destruct ky as [ty hy];exact(multiplication_zero_left _ _ _ ty hy).
Qed.
Lemma large_left n b x y i j p q:known x->known y->handlers n(binary b x y)->
 Typed ctx(run p)(atom n x i)->Typed ctx(run q)(atom n y j)->
 n<i->(b=true->j<>0)->
 Typed ctx(run(call(name(32+S n))(ord_trans(threshold n)x(binary b x y)p
 (if b then invoke Law_le_mul_left(fields x++fields y++[positive n y j q])
  else invoke Law_le_add_left(fields x++fields y)))))(lift_closed Bottom).
Proof.
 intros kx ky hs ep eq large nz;apply(arrow_application _ _ _ _ _ (last_handler _ _ hs)).
 apply(le_trans_at (threshold n)x(binary b x y)p _);try arithmetic_object.
 - unfold atom in ep;now rewrite (proj2(Nat.leb_gt i n)large) in ep.
 - destruct b;[pose proof(positive_typed n y j q (nz eq_refl)ky eq)as pos|];
   destruct kx as [tx hx],ky as [ty hy].
   + exact(multiplication_order_left _ _ _ _ _ _ tx ty hx hy pos).
   + exact(addition_order_left _ _ _ _ _ tx ty hx hy).
Qed.
Lemma large_right n b x y i j p q:known x->known y->handlers n(binary b x y)->
 Typed ctx(run p)(atom n x i)->Typed ctx(run q)(atom n y j)->
 n<j->(b=true->i<>0)->
 Typed ctx(run(call(name(32+S n))(ord_trans(threshold n)y(binary b x y)q
 (if b then invoke Law_le_mul_right(fields x++fields y++[positive n x i p])
  else invoke Law_le_add_right(fields x++fields y)))))(lift_closed Bottom).
Proof.
 intros kx ky hs ep eq large nz;apply(arrow_application _ _ _ _ _ (last_handler _ _ hs)).
 apply(le_trans_at (threshold n)y(binary b x y)q _);try arithmetic_object.
 - unfold atom in eq;now rewrite (proj2(Nat.leb_gt j n)large) in eq.
 - destruct b;[pose proof(positive_typed n x i p (nz eq_refl)kx ep)as pos|];
   destruct kx as [tx hx],ky as [ty hy].
   + exact(multiplication_order_right _ _ _ _ _ _ tx ty hx hy pos).
   + exact(addition_order_right _ _ _ _ _ tx ty hx hy).
Qed.
Theorem binary_typed n b x y i j p q:known x->known y->handlers n(binary b x y)->
 Typed ctx(run p)(atom n x i)->Typed ctx(run q)(atom n y j)->
 Typed ctx(run(binary_branch n b x y i j p q))(lift_closed Bottom).
Proof.
 intros kx ky hs ep eq;unfold binary_branch.
 destruct((i<=?n)&&(j<=?n))eqn:both.
 - destruct(proj1(Bool.andb_true_iff _ _)both)as [smalli smallj].
   unfold atom in ep,eq;rewrite smalli in ep;rewrite smallj in eq.
   exact(finite_typed _ _ _ _ _ _ _ _ kx ky hs ep eq).
 - destruct(b&&(i=?0))eqn:zi.
   + destruct(proj1(Bool.andb_true_iff _ _)zi)as [-> hi];apply Nat.eqb_eq in hi;subst i.
     exact(zero_typed _ false _ _ _ kx ky hs ep).
   + destruct(b&&(j=?0))eqn:zj.
     * destruct(proj1(Bool.andb_true_iff _ _)zj)as [-> hj];apply Nat.eqb_eq in hj;subst j.
       exact(zero_typed _ true _ _ _ kx ky hs eq).
     * destruct(i<=?n)eqn:smalli;cbn [negb].
       -- apply(large_right _ _ _ _ i j _ _ kx ky hs ep eq).
          ++ cbn in both;now apply Nat.leb_gt.
          ++ intros ->;apply Nat.eqb_neq;exact zi.
       -- apply(large_left _ _ _ _ i j _ _ kx ky hs ep eq).
          ++ now apply Nat.leb_gt.
          ++ intros ->;apply Nat.eqb_neq;exact zj.
Qed.
Theorem step_typed n x i e:known x->handlers n(unary x)->Typed ctx(run e)(atom n x i)->
 Typed ctx(run(if i<=?n then output n (unary x)(S i)
     (invoke Law_succ_congr(fields x++fields(numerical i)++[e]))
 else call(name(32+S n))(ord_trans(threshold n)x(unary x)e(invoke Law_le_succ(fields x)))))(lift_closed Bottom).
Proof.
 intros kx hs hyp;unfold atom in hyp;destruct(i<=?n).
 - apply(output_typed n (unary x)(S i)_ (unary_known _ kx)hs).
   destruct kx as [tx hx];destruct(num_known i)as [ti hi].
   exact(successor_congruence _ _ _ _ _ _ tx ti hx hi hyp).
 - apply(arrow_application _ _ _ _ _ (last_handler _ _ hs)).
   apply(le_trans_at (threshold n)x(unary x)e _);try arithmetic_object;[exact hyp|].
   destruct kx as [tx hx];exact(order_successor _ _ _ tx hx).
Qed.
End Branch.
Print Assumptions binary_typed.
Print Assumptions step_typed.
