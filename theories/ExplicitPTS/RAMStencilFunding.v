From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMStencil PRAMStencilBudget RAMStencilGrade RAMScalarAvailable RAMScalarFunding.
Import ListNotations.
Lemma funded_widen op q:forall f k h,k<=h->funded op q f k->funded op q f h.
Proof.
 induction q;intros f k h K F;cbn [funded] in *.
 - exact I.
 - unfold small_word in *;lia.
 - unfold small_clock,small_word in *;lia.
 - exact I.
 - destruct F;split;[eapply IHq1|eapply IHq2];eassumption.
 - destruct F;split;[eapply IHq1|eapply IHq2];eassumption.
 - destruct F as [C [Idx [Seed Body]]];split;[unfold small_clock,small_word in *;lia|].
   split;[intros j J;specialize(Idx j J);lia|];split;[eapply IHq1;eassumption|intros;eapply IHq2;[exact K|auto]].
 - destruct F as [C [P Q]];split;[unfold small_word in *;lia|];split;[eapply IHq1|eapply IHq2];eassumption.
Qed.
Definition supplies flags q:=exists F:nat->nat, polynomial F /\ forall k f,length f<=length flags->fields flags k f->funded budget q f (F k).
Lemma funded_pair flags a b: supplies flags a->supplies flags b->
 exists F:nat->nat,polynomial F /\ forall k f,length f<=length flags->fields flags k f->
 funded budget a f (F k) /\funded budget b f (F k).
Proof.
 intros [X [PX A]] [Y [PY B]];exists(fun k=>X k+Y k);split;[now apply poly_add|].
 intros k f L V;split;[eapply funded_widen;[|apply A;eassumption]|eapply funded_widen;[|apply B;eassumption]];lia.
Qed.
Theorem funding q:forall flags,graded flags q=true->supplies flags q.
Proof.
 induction q as [t|s|s|i|a A b B|a A b B|s seed A body B|s a A b B];intros flags G;cbn [graded] in G;unfold supplies;
 try solve[exists(fun _=>0);split;[apply poly_const|intros;exact I]].
 - destruct(grade flags s) as [g|] eqn:H;[|discriminate];exists (estimate s (length flags));split;[apply poly_estimate|].
   intros;eapply word_bound;eauto.
 - destruct(grade flags s) as [[|]|] eqn:H;try discriminate;exists (allowance s (length flags));split;[apply poly_allowance|].
   intros k f L V;exact(proj1(clock_bound s flags (length flags) k f H L V)).
 - apply andb_true_iff in G as [M N];exact(funded_pair _ _ _ (A _ M) (B _ N)).
 - apply andb_true_iff in G as [M N];exact(funded_pair _ _ _ (A _ M) (B _ N)).
 - apply andb_true_iff in G as [G T];apply andb_true_iff in G as [G S];destruct(grade flags s) as [[|]|] eqn:H;try discriminate.
   destruct(A _ S) as [X [PX Aready]];destruct(B _ T) as [Y [PY Bready]].
   set (next:=fun k=>k+bound s k);exists(fun k=>allowance s (length flags) k +X k+Y(next k)).
   split;[apply poly_add;[apply poly_add;auto using poly_allowance|apply poly_comp;[exact PY|apply poly_add;auto using poly_identity,bound_poly]]|].
   intros k f L V;destruct(clock_bound _ _ _ _ _ H L V) as [Clock Idx].
   destruct(sound _ _ _ H _ _ V) as [_ R];specialize(R eq_refl).
   cbn [funded];split;[unfold small_clock,small_word in *;lia|].
   split;[intros j J;specialize(Idx j J);lia|];split;[eapply funded_widen;[|exact(Aready _ _ L V)];lia|].
   intros j J;assert(NV:fields(true::flags)(next k)(j::f)) by (apply push;[eapply field_mono;[|exact V]|];unfold next;lia).
   eapply funded_widen;[|apply Bready;[cbn;lia|exact NV]];lia.
 - apply andb_true_iff in G as [G N];apply andb_true_iff in G as [G M];destruct(grade flags s) as [g|] eqn:H;try discriminate.
   destruct(funded_pair _ _ _ (A _ M)(B _ N)) as [X [PX Both]].
   exists(fun k=>estimate s (length flags) k+X k);split;[apply poly_add;auto using poly_estimate|].
   intros k f L V;destruct(Both _ _ L V) as [Fa Fb];cbn [funded];split.
   + pose proof(word_bound _ _ _ _ _ _ H L V);unfold small_word in *;lia.
   + split;eapply funded_widen;[|exact Fa| |exact Fb];lia.
Qed.
