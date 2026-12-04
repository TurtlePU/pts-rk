(** Compare the actual R formulas with the finite Hw structure at every
    standard height and with Ackermann membership on the unbounded carrier. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes FiniteModel.
From Uniform Require Import Language GroundLogic Certificates Selector Validation.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Arithmetic.
Import FirstOrder FunctionalSyntax.
Local Abbreviation tower := FiniteCodes.tower.
Local Abbreviation hull := FiniteCodes.hull.
Fixpoint number {n} (e:Fin n->nat) (t:term n) :=
 match t with variable i=>e i | zero=>0 | successor u=>S(number e u)
 | addition u v=>number e u+number e v | multiplication u v=>number e u*number e v end.
Fixpoint sat {n} (e:Fin n->nat) (a:formula n) : Prop :=
 match a with equal u v=>number e u=number e v | less_equal u v=>number e u<=number e v
 | falsity=>False | implication p q=>sat e p -> sat e q | conjunction p q=>sat e p /\ sat e q
 | disjunction p q=>sat e p \/ sat e q | universal p=>forall x,sat (fin_match x e) p
 | existential p=>exists x,sat (fin_match x e) p end.
Lemma number_ren {n m} (f:Fin n->Fin m) v e (t:term n) (eqn:forall i,v(f i)=e i):
 number v(trename f t)=number e t.
Proof. induction t;cbn;congruence. Qed.
Lemma lift {n} e (t:term n) x : number (fin_match x e)(trename fsucc t)=number e t.
Proof. apply number_ren;reflexivity. Qed.
Lemma num {n} e k : @number n e(numeral k)=k.
Proof. induction k;cbn;congruence. Qed.
Lemma tm_value {n} e (env:nat->term n) v t (eqn:forall i,number e(env i)=v i):
 number e(tm env t)=value v t.
Proof. induction t;cbn;try apply num;congruence. Qed.
Lemma expansion s {n} e (env:nat->term n) v (eqn:forall i,number e(env i)=v i):
 sat e(fm env s)<->holds v s.
Proof.
 revert n e env v eqn;induction s;intros;cbn [fm sat holds].
 - now rewrite !(tm_value e env v _ eqn).
 - now rewrite !(tm_value e env v _ eqn).
 - reflexivity.
 - now rewrite (IHs1 _ e env v eqn),(IHs2 _ e env v eqn).
 - now rewrite (IHs1 _ e env v eqn),(IHs2 _ e env v eqn).
 - now rewrite (IHs1 _ e env v eqn),(IHs2 _ e env v eqn).
 - assert (next:forall x j, number(fin_match x e)(up env i j)=set v i x j).
   { intros;unfold up,set;destruct(j=?i);[reflexivity|now rewrite lift,eqn]. }
   split;intros h x;apply (IHs _ _ _ _ (next x)),h.
 - assert (next:forall x j, number(fin_match x e)(up env i j)=set v i x j).
   { intros;unfold up,set;destruct(j=?i);[reflexivity|now rewrite lift,eqn]. }
   split;intros [x h];exists x;apply (IHs _ _ _ _ (next x)),h.
Qed.
Lemma level_value {n} e (k b:term n) :
 sat e(level k b) <-> number e b=tower(S(number e k)).
Proof. unfold level;rewrite (expansion _ e _ (fun i=>number e(set(valuation k)1 b i)) (fun _=>eq_refl)).
 apply Arithmetic.level_exact. Qed.
Lemma bit_value {n} e (x y:term n) :
 sat e(Graphs.bit x y) <-> FiniteCodes.member (number e x) (number e y).
Proof. unfold Graphs.bit;rewrite (expansion _ e _ (fun i=>number e(if i=?16 then y else x)) (fun _=>eq_refl)).
 apply Arithmetic.bit_exact. Qed.
Lemma local_value v : holds v local.
Proof.
 split.
 - split;[apply Nat.le_refl|]. split;[intros i I j J;change(i<=v 0) in I;change(j<=i) in J;change(j<=v 0);lia|].
   split;[intro i;change(i<=v 0 \/ S(v 0)<=i);lia|].
   split;[intro i;apply Nat.le_ge_cases|]. intros i I J;change(i<=v 0) in I;change(v 0<=i) in J;change(i=v 0);lia.
 - split.
   + intros i I. change(i<=v 0) in I. split.
     * destruct i;[now left|right;exists i;split;[change(i<=v 0);lia|reflexivity]].
     * intros j J;change(S i<>0 /\ (S i=S j->i=j) /\ i+0=i /\ i+S j=S(i+j) /\ i*0=0 /\ i*S j=i*j+i);nia.
   + exists (tower(S(v 0)));apply Arithmetic.level_exact;reflexivity.
Qed.
Lemma good_value {n} e (t:term n) : sat e(good t).
Proof. unfold good. apply (proj2 (expansion _ e _ _ (fun _=>eq_refl))).
 split;[apply local_value|intros i _;apply local_value]. Qed.

Definition band x h := exists j, tower j<=x<tower(S j) /\ S h=tower(S j).
Lemma band_value {n} e (x h:term n) : sat e(Graphs.band x h) <-> band (number e x) (number e h).
Proof.
 unfold Graphs.band;cbn [sat number]. set (a:=number e x);set(t:=number e h).
 split.
 - intros [_ [[X T]|[i [lo [one [two [low high]]]]]]].
   + exists 0;cbn;lia.
   + apply level_value in one,two. cbn [number fin_match] in one,two.
     rewrite !lift in two,low,high. exists(S i);cbn [number fin_match] in low,high;unfold a,t in *. repeat rewrite lift in high.
     change(lo=tower(S i)) in one; change(S(number e h)=tower(S(S i))) in two;lia.
 - intros [j [[low hi] eqt]]. split;[lia|]. destruct j as [|i].
   + left;cbn in low,hi,eqt;lia.
   + right;exists i,(tower(S i));split;[apply level_value;reflexivity|].
     split;[apply level_value;cbn [number fin_match];rewrite !lift;exact eqt|].
     cbn [number fin_match];rewrite !lift;unfold a,t in *;lia.
Qed.
Lemma band_unique x h k : band x h -> band x k -> h=k.
Proof.
 intros [i [[lo hi] H]] [j [[lo' hi'] K]]. destruct(Nat.lt_trichotomy i j) as [lt|[->|gt]];[|lia|].
 - pose proof (FiniteCodes.tower_mono (S i) j lt);lia.
 - pose proof (FiniteCodes.tower_mono (S j) i gt);lia.
Qed.
Lemma complete_rank x h : band x h -> band h h.
Proof. intros [i [[lo hi] H]]. exists i;lia. Qed.
Lemma hull_band k x : x<tower k -> band x (hull k x).
Proof.
 induction k;intros size;[inversion size|]. cbn [hull];destruct (x<?tower k) eqn:old.
 - apply IHk,Nat.ltb_lt,old.
 - exists k;split;[apply Nat.ltb_ge in old;lia|]. rewrite Nat.ones_equiv.
   change (S(Nat.pred(tower(S k)))=tower(S k)). pose proof(FiniteCodes.tower_step k);lia.
Qed.
Lemma hull_total x : band x (hull (S(S x)) x).
Proof. apply hull_band;pose proof(Arithmetic.height_le (S(S x)));lia. Qed.
Lemma band_bit x h y k : band x h -> band y k ->
 (FiniteCodes.member x y <-> h<k /\ (y=k \/ FiniteCodes.member x y)).
Proof.
 intros [i [[low hi] H]] [j [[yl yh] K]].
 split.
 - intros m. split;[|now right]. pose proof (proj1 (FiniteCodes.low_bits y (tower j)) yh x m) as sm.
   assert(i<j) by (destruct(Nat.lt_ge_cases i j);[assumption|pose proof(FiniteCodes.tower_mono j i ltac:(lia));lia]).
   pose proof(FiniteCodes.tower_mono (S(S i)) (S j) ltac:(lia)).
   pose proof(FiniteCodes.tower_step (S i));lia.
 - intros [less [->|yes]];[|exact yes].
   assert(i<j) by (destruct(Nat.lt_ge_cases i j);[assumption|pose proof(FiniteCodes.tower_mono (S j)(S i) ltac:(lia));lia]).
   assert (k=Nat.ones (tower j)) as ->.
   { rewrite Nat.ones_equiv. change (k=Nat.pred(tower(S j)));lia. }
   apply Nat.ones_spec_iff. pose proof (FiniteCodes.tower_mono (S i) j ltac:(lia));lia.
Qed.
Theorem edge_value {n} e (x h y k:term n) :
 band (number e x) (number e h) -> band (number e y) (number e k) ->
 (sat e(Graphs.member x h y k) <-> FiniteCodes.member (number e x) (number e y)).
Proof. intros X Y;unfold Graphs.member,UniformTest.Order.member,neg;cbn [sat].
 rewrite bit_value. symmetry. eapply iff_trans;[exact (band_bit _ _ _ _ X Y)|].
 split;intros [order rest];split;[lia|exact rest|lia|exact rest]. Qed.
Print Assumptions band_value.
Print Assumptions hull_band.
Print Assumptions edge_value.
