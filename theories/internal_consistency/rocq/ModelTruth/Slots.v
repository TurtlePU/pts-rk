(** External structural compilation into one standard relation algebra. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Syntax HSetoidSemantics.
From AppendixA Require FiniteModel FiniteCodes.
From ModelTruth Require Assignment AlgebraSeed.
Module H := Hw.Syntax.
Module M := AppendixA.FiniteModel.
Module Data := ModelData.Table.

Fixpoint width p :=
 match p with
 | H.Imp a b => Nat.max (width a) (width b)
 | H.Not a | H.All a => width a
 | _ => Assignment.slots p end.

Lemma radix k : S (Data.top k)=Data.size k.
Proof. unfold Data.top. apply Nat.succ_pred_pos,Assignment.radix. Qed.

Lemma split_pack k : forall s d rho, s<=d -> exists q,
 Assignment.pack k d rho = Assignment.pack k s rho + Data.size k^s*q.
Proof.
 induction s as [|s ih];intros d rho le.
 - exists (Assignment.pack k d rho);cbn;lia.
 - destruct d as [|d];[lia|].
   destruct (ih d (fun i=>rho(S i)) ltac:(lia)) as [q tail]. exists q.
   cbn [Assignment.pack Nat.pow]. unfold Assignment.push. rewrite tail. nia.
Qed.

Lemma push_pack k s rho x :
 AlgebraSeed.pushed (Data.top k) s (Assignment.pack k s rho)(M.val k x) =
 Assignment.pack k s (HSetoidSemantics.hs_extend (M.model k) x rho).
Proof.
 unfold AlgebraSeed.pushed,AlgebraSeed.count;rewrite radix.
 set (ext:=HSetoidSemantics.hs_extend (M.model k) x rho).
 replace (M.val k x + Data.size k * Assignment.pack k s rho)
    with (Assignment.pack k (S s) ext) by (unfold ext;cbn [Assignment.pack];unfold Assignment.push;apply f_equal,Nat.mul_comm).
 destruct(split_pack k s (S s) ext ltac:(lia)) as [q split]. rewrite split,Nat.mul_comm with (n:=Data.size k^s).
 rewrite Nat.Div0.mod_add,Nat.mod_small;auto using Assignment.fits.
Qed.

Definition atom k s p := FiniteCodes.mask
 (fun e => if M.sat_dec k p (Assignment.get k e) then true else false) (Data.size k ^ s).
Definition arrow m a b := FiniteCodes.mask (fun e=>negb (Nat.testbit a e) || Nat.testbit b e) m.
Fixpoint relation k s p :=
 match p with
 | H.Imp a b => arrow (Data.size k ^ s) (relation k s a) (relation k s b)
 | H.Not a => AlgebraSeed.complement (Data.top k) s (relation k s a)
 | H.All a => AlgebraSeed.universal (Data.top k) s (relation k s a)
 | _ => atom k s p end.

Lemma atom_correct k s p rho (fits:Assignment.slots p<=s) :
 FiniteCodes.member (Assignment.pack k s rho)(atom k s p) <->
 HSetoidSemantics.hs_formula_denote (M.model k) rho p.
Proof.
 unfold atom;rewrite FiniteCodes.mask_spec.
 pose proof(Assignment.fits k s rho).
 pose proof(Assignment.agree k p (Assignment.get k (Assignment.pack k s rho)) rho
   (fun i hi=>Assignment.at_slot k s rho i ltac:(lia))) as same.
 destruct(M.sat_dec k p (Assignment.get k (Assignment.pack k s rho)));intuition discriminate.
Qed.

Lemma relation_fits k s p :
 relation k s p < AlgebraSeed.relations (Data.top k) s.
Proof. destruct p;cbn [relation];unfold atom,arrow,AlgebraSeed.relations,AlgebraSeed.complement,
 AlgebraSeed.universal,AlgebraSeed.count;rewrite !radix;apply AlgebraSeed.mask_fits. Qed.

Theorem represents k s p : width p<=s -> forall rho,
 FiniteCodes.member (Assignment.pack k s rho)(relation k s p) <->
 HSetoidSemantics.hs_formula_denote (M.model k) rho p.
Proof.
 induction p as [t u|f t|f t u|f t u v|a ia b ib|a ia|a ia];intros fit rho;
 try apply (atom_correct k s _ rho fit).
 - cbn [width] in fit. cbn [relation HSetoidSemantics.hs_formula_denote]. unfold arrow.
   rewrite FiniteCodes.mask_spec. pose proof(Assignment.fits k s rho).
   rewrite <-(ia ltac:(lia) rho),<-(ib ltac:(lia) rho). unfold FiniteCodes.member.
   destruct (Nat.testbit (relation k s a) (Assignment.pack k s rho)),
            (Nat.testbit (relation k s b) (Assignment.pack k s rho));cbn;intuition discriminate.
 - cbn [relation HSetoidSemantics.hs_formula_denote]. unfold AlgebraSeed.complement,AlgebraSeed.count.
   rewrite radix,FiniteCodes.mask_spec,<-(ia fit rho). pose proof(Assignment.fits k s rho).
   unfold FiniteCodes.member;destruct(Nat.testbit (relation k s a)(Assignment.pack k s rho));cbn;intuition discriminate.
 - cbn [relation HSetoidSemantics.hs_formula_denote]. rewrite AlgebraSeed.universal_spec.
   + split.
     * intros all x. apply (proj1(ia fit _)). rewrite <-push_pack. apply all,Data.top_spec,M.bound.
     * intros all i range. apply Data.top_spec in range. pose proof(all (M.box k i)) as member.
       apply (proj2(ia fit _)) in member. rewrite <-push_pack,M.unbox in member by exact range. exact member.
   + unfold AlgebraSeed.count;rewrite radix;apply Assignment.fits.
Qed.
Print Assumptions push_pack.
Print Assumptions represents.

Lemma all_assignments k : forall s e, e<Data.size k^s ->
 Assignment.pack k s (Assignment.get k e)=e.
Proof.
 induction s as [|s ih];intros e small;[cbn in *;lia|].
 cbn [Nat.pow] in small. cbn [Assignment.pack]; unfold Assignment.push.
 change (M.val k (M.box k (e mod Data.size k))+
         Assignment.pack k s (Assignment.get k (e/Data.size k))*Data.size k=e).
 pose proof(Assignment.radix k).
 rewrite M.unbox by (change (e mod Data.size k < Data.size k);apply Nat.mod_upper_bound;lia).
 rewrite ih by (apply Nat.Div0.div_lt_upper_bound;nia).
 pose proof(Nat.div_mod e (Data.size k) ltac:(lia));nia.
Qed.

Corollary at_code k s p e (fits:width p<=s)(env:e<Data.size k^s) :
 FiniteCodes.member e (relation k s p) <->
 HSetoidSemantics.hs_formula_denote (M.model k) (Assignment.get k e) p.
Proof. pose proof(represents k s p fits (Assignment.get k e)) as eqv.
 now rewrite all_assignments in eqv by exact env. Qed.

Corollary separate k s p rho a (fits:width p<=s) :
 exists b:M.element k, forall x, M.inc k x b <->
 M.inc k x a /\ HSetoidSemantics.hs_formula_denote (M.model k)
                     (HSetoidSemantics.hs_extend (M.model k) x rho) p.
Proof.
 destruct (AlgebraSeed.slice k s (relation k s p)(Assignment.pack k s rho) a) as [b ok].
 exists b;intro x;rewrite ok,push_pack,represents by exact fits;reflexivity.
Qed.
Print Assumptions at_code.
Print Assumptions separate.

Lemma pack_agree k s : forall rho tau,
 (forall i,i<s -> rho i=tau i) -> Assignment.pack k s rho=Assignment.pack k s tau.
Proof.
 induction s as [|s ih];intros rho tau same;[reflexivity|].
 cbn [Assignment.pack];unfold Assignment.push. rewrite (same 0 ltac:(lia)).
 rewrite (ih (fun i=>rho(S i))(fun i=>tau(S i)));[reflexivity|].
 intros i small;apply same;lia.
Qed.

(** Even the genuine two-element model distinguishes the first two omitted
    variables. No relation at one fixed standard width can represent them. *)
Theorem omitted_coordinates s : ~ exists r, forall rho,
 FiniteCodes.member (Assignment.pack 1 s rho) r <->
 HSetoidSemantics.hs_formula_denote (M.model 1) rho (H.Eq (H.Var s)(H.Var (S s))).
Proof.
 intros [r works].
 set (zero:=M.base 1). set (one:=M.box 1 1).
 assert (different:one<>zero).
 { intro eqn. apply (f_equal (M.val 1)) in eqn.
   unfold one,zero in eqn;rewrite M.unbox in eqn by (cbv;lia);discriminate. }
 set (rho:=fun _:nat=>zero). set (tau:=fun i=>if i=?s then one else zero).
 assert (same:Assignment.pack 1 s rho=Assignment.pack 1 s tau).
 { apply pack_agree;intros i small. unfold rho,tau;rewrite (proj2(Nat.eqb_neq i s)ltac:(lia));reflexivity. }
 pose proof(proj2(works rho) eq_refl) as at_rho. rewrite same in at_rho.
 apply (proj1(works tau)) in at_rho. change(tau s=tau(S s)) in at_rho.
 unfold tau in at_rho;rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq (S s) s)ltac:(lia)) in at_rho;contradiction.
Qed.
Print Assumptions omitted_coordinates.
