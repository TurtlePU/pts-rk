(** Every valuation of a standard formula has a finite numeral representative.
    Extending that numeral implements the original Hw de Bruijn binder. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Syntax HSetoidSemantics.
From AppendixA Require FiniteModel FiniteCodes.
From ModelData Require Table.
Module H := Hw.Syntax.
Module M := AppendixA.FiniteModel.
Module Sema := Hw.HSetoidSemantics.

Definition push k x e := M.val k x + e * Table.size k.
Fixpoint get k (e i : nat) : M.element k :=
 match i with
 | 0 => M.box k (e mod Table.size k)
 | S j => get k (e / Table.size k) j
 end.
Fixpoint pack k d (rho : nat -> M.element k) :=
 match d with
 | 0 => 0
 | S t => push k (rho 0) (pack k t (fun i => rho (S i)))
 end.
Lemma radix k : 0 < Table.size k.
Proof. unfold Table.size. pose proof (FiniteCodes.tower_step k); lia. Qed.
Lemma extend k x e i : get k (push k x e) i =
 Sema.hs_extend (M.model k) x (get k e) i.
Proof.
 pose proof (M.bound k x) as h. change (M.val k x < Table.size k) in h.
 destruct i; cbn [get Sema.hs_extend]; unfold push.
 - rewrite Nat.Div0.mod_add, Nat.mod_small by lia. now apply M.ext,M.unbox.
 - rewrite Nat.div_add, Nat.div_small by lia. reflexivity.
Qed.
Lemma at_slot k d rho i : i < d -> get k (pack k d rho) i = rho i.
Proof.
 revert rho i. induction d; intros rho i hi; [lia|].
 cbn [pack]. rewrite extend; destruct i; [reflexivity|]. exact (IHd (fun j => rho (S j)) i ltac:(lia)).
Qed.
Lemma fits k d rho : pack k d rho < Table.size k ^ d.
Proof.
 revert rho. induction d; intro rho; [cbn;lia|].
 cbn [pack Nat.pow]; unfold push. pose proof (IHd (fun i => rho(S i))).
 pose proof (M.bound k (rho 0)) as bound. change (M.val k (rho 0) < Table.size k) in bound. nia.
Qed.
Fixpoint term_slots t :=
 match t with
 | H.Var i => S i | H.Fn0 _ => 0 | H.Fn1 _ t => term_slots t
 | H.Fn2 _ t u => Nat.max (term_slots t) (term_slots u)
 end.
Fixpoint slots p :=
 match p with
 | H.Eq t u | H.Rel2 _ t u => Nat.max (term_slots t) (term_slots u)
 | H.Rel1 _ t => term_slots t
 | H.Rel3 _ t u v => Nat.max (term_slots t) (Nat.max (term_slots u) (term_slots v))
 | H.Imp a b => Nat.max (slots a) (slots b) | H.Not a => slots a
 | H.All a => Nat.pred (slots a)
 end.
Lemma term_agree k t rho tau (same : forall i, i < term_slots t -> rho i = tau i) :
 Sema.hs_term_denote (M.model k) rho t = Sema.hs_term_denote (M.model k) tau t.
Proof.
 induction t; cbn [Sema.hs_term_denote term_slots] in *; try reflexivity.
 - apply same; lia.
 - destruct n; [now rewrite IHt|reflexivity].
Qed.
Lemma agree k p : forall rho tau, (forall i, i < slots p -> rho i = tau i) ->
 (Sema.hs_formula_denote (M.model k) rho p <-> Sema.hs_formula_denote (M.model k) tau p).
Proof.
 induction p as [t u|r t|r t u|r t u v|p ih q jh|p ih|p ih]; intros rho tau same;
 cbn [slots Sema.hs_formula_denote] in *; try reflexivity.
 - rewrite (term_agree k t rho tau), (term_agree k u rho tau); try reflexivity; intros; apply same; lia.
 - destruct (r =? 0); [|reflexivity]. rewrite (term_agree k t rho tau), (term_agree k u rho tau);
   try reflexivity; intros; apply same; lia.
 - rewrite (ih rho tau), (jh rho tau); try reflexivity; intros; apply same; lia.
 - now rewrite (ih rho tau same).
 - assert (lifted : forall x i, i < slots p ->
       Sema.hs_extend (M.model k) x rho i = Sema.hs_extend (M.model k) x tau i).
   { intros x [|i] hi; [reflexivity|]. apply same; lia. }
   split; intros h x; apply (ih _ _ (lifted x)), h.
Qed.
Theorem represented k p rho :
 Sema.hs_formula_denote (M.model k) (get k (pack k (slots p) rho)) p <->
 Sema.hs_formula_denote (M.model k) rho p.
Proof. apply agree,at_slot. Qed.
Print Assumptions extend.
Print Assumptions represented.
