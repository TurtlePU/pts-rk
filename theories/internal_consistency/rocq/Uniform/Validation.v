(** Read the implemented formula in the standard natural numbers, allowing
    arbitrary table codes. The rank bound keeps every power read inside the
    checked doubling interval. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From AppendixA Require FiniteCodes.
From Uniform Require Import Language GroundLogic Certificates FiniteTable.

Fixpoint holds (v:nat->nat) s : Prop := match s with
| Eq t u => value v t=value v u | Le t u => value v t<=value v u | Bot=>False
| Both a b=>holds v a /\ holds v b | Either a b=>holds v a \/ holds v b
| Arr a b=>holds v a->holds v b | All i a=>forall x,holds(set v i x)a
| Ex i a=>exists x,holds(set v i x)a end.
Definition entry c b i u := Nat.divide(divisor c(address i u))b.
Lemma row_iff v c b i u (B:b<>10)(C:c<>10)
 (I:forall j,value(set v 10 j)i=value v i)(U:forall j,value(set v 10 j)u=value v u):
 holds v(row(V c)(V b)i u)<->entry(v c)(v b)(value v i)(value v u).
Proof.
 cbn [row witness holds value factor index]. unfold entry,divisor,address.
 setoid_rewrite I;setoid_rewrite U. unfold set;rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq _ _)B),(proj2(Nat.eqb_neq _ _)C).
 split;[intros [j [_ H]];exists j;exact H|intros [j H];exists j;split;nia].
Qed.
Local Ltac row_fact := rewrite row_iff by (first [discriminate|intros;reflexivity]).
Definition single z (R:nat->nat->Prop) :=
 forall i x y, i<=z->x<=z->y<=z->R i x->R i y->x=y.
Lemma function_read v c b (C:c=2 \/ c=4)(B:b=3 \/ b=5):
 holds v(functional 6 7 8 (fun i u=>row(V c)(V b)i u)(V 1))->
 single(v 1)(entry(v c)(v b)).
Proof.
 intros H i x y I X Y A D. specialize(H i I x X y Y);apply H;split;
 destruct C as [-> | ->],B as [-> | ->];row_fact;assumption.
Qed.
Definition follows z top (R:nat->nat->Prop)(step:nat->nat->Prop):=
 forall i,i<top->exists x y,x<=z /\ y<=z /\ R i x /\ R(S i)y /\ step x y.
Lemma power_steps v : holds v(increment power (fun a b=>Eq b(Plus a a))(V 9)(V 1))->
 follows(v 1)(v 9)(entry(v 2)(v 3))(fun x y=>y=x+x).
Proof.
 intros H i I. destruct(H i ltac:(change(i<=v 9);lia) ltac:(change(i<>v 9);lia))as [x [X [y [Y [A [B C]]]]]].
 exists x,y;repeat split;try assumption;unfold power in *.
 - apply row_iff in A;try exact A;try discriminate;intros;reflexivity.
 - apply row_iff in B;try exact B;try discriminate;intros;reflexivity.
Qed.
Lemma rank_steps v : holds v(increment rank rank_power (V 0)(V 1))->
 follows(v 1)(v 0)(entry(v 4)(v 5))(fun x y=>x<=v 9 /\ y<=v 9 /\ entry(v 2)(v 3)x y).
Proof.
 intros H i I. destruct(H i ltac:(change(i<=v 0);lia)ltac:(change(i<>v 0);lia))as [x [X [y [Y [A [B [L [M C]]]]]]]].
 exists x,y;repeat split;try assumption;unfold rank,power in *.
 - apply row_iff in A;try exact A;try discriminate;intros;reflexivity.
 - apply row_iff in B;try exact B;try discriminate;intros;reflexivity.
 - apply row_iff in C;try exact C;try discriminate;intros;reflexivity.
Qed.

Lemma read_power z top R (L:top<=z)(Z:1<=z)(F:single z R)
 (base:R 0 1)(edges:follows z top R(fun x y=>y=x+x)):
 forall i,i<=top -> 2^i<=z /\ R i (2^i).
Proof.
 induction i;intro I;[split;auto|]. destruct(IHi ltac:(lia))as [P RR].
 destruct(edges i ltac:(lia))as [x [y [X [Y [H [J K]]]]]].
 pose proof(F i x (2^i)ltac:(lia)X P H RR)as ->.
 replace(2^S i)with y by(cbn;lia);auto.
Qed.
Lemma read_rank z top last (T P:nat->nat->Prop)(M:top<=z)(L:last<=z)(F:single z T)(K:single z P)
 (base:T 0 0)(edges:follows z top T(fun x y=> x<=last /\ y<=last /\ P x y))
 (pow:forall i,i<=last->2^i<=z /\ P i(2^i)):
 forall i,i<=top-> FiniteCodes.tower i<=z /\ T i(FiniteCodes.tower i).
Proof.
 induction i;intro I;[split;[cbn;lia|exact base]|]. destruct(IHi ltac:(lia))as [P0 R].
 destruct(edges i ltac:(lia))as [x [y [X [Y [H [J [B [C D]]]]]]]].
 pose proof(F i x _ ltac:(lia) X P0 H R)as ->.
 destruct(pow _ B)as [V A]. pose proof(K _ y _ P0 Y V D A)as ->. split;assumption.
Qed.
Theorem checked_size v (L:v 9<=v 1)(M:v 0<=v 1)(Z:1<=v 1)(C:holds v checked):
 v 1=FiniteCodes.tower(S(v 0)).
Proof.
 destruct C as [P [R [PB [RB [RE [PE [PS RS]]]]]]].
 apply function_read in P,R;try (left;reflexivity);try (right;reflexivity).
 apply power_steps in PS;apply rank_steps in RS.
 unfold power,rank in PB,RB,RE,PE.
 apply row_iff in PB,RB,RE,PE;try discriminate;try (intros;reflexivity).
 pose(pow:=read_power _ _ _ L Z P PB PS).
 destruct(read_rank _ _ _ _ _ M L R P RB RS pow (v 0) ltac:(reflexivity))as [A B].
 pose proof(R _ _ _ M L A RE B)as E.
 change(v 9=FiniteCodes.tower(v 0))in E.
 destruct(pow(v 9)ltac:(reflexivity))as [V J].
 change(entry(v 2)(v 3)(v 9)(v 1))in PE.
 pose proof(P _ _ _ L (Nat.le_refl _) V PE J)as H. now rewrite E in H.
Qed.
Theorem level_size v:holds v level_template->v 1=FiniteCodes.tower(S(v 0)).
Proof.
 intros [[M [Z _]] [a [b [c [d [l [L C]]]]]]].
 exact(checked_size _ L M Z C).
Qed.
Corollary no_foldback:forall v,v 0=4->v 1=4->~holds v level_template.
Proof. intros v H J K;pose proof(level_size _ K)as E;rewrite J,H in E;change(4=2^16)in E;assert(16<2^16)by(apply Nat.pow_gt_lin_r;lia);lia. Qed.
Print Assumptions level_size.
Print Assumptions no_foldback.
