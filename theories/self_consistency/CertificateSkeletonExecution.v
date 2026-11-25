(** Actual costed execution of all five skeleton transport instructions.
    Endpoint/type substitution, views, recursive calls, stripping and packet
    operations are counted. The value is exactly the existing raw visit. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateTraversalCost
  CertificateTypingSkeleton CertificateSkeletonPackets CertificateSkeletonViews
  CertificateSkeletonTransport CertificateSkeletonPacketCost CertificateSkeletonEndpointCost
  CertificateSkeletonRawBounds CertificateParallelTraces.

Module CertificateSkeletonExecution.
Import NativeProofCodes.NativeProofCodes CertificateTraversalCost.CertificateTraversalCost
  CertificateTypingSkeleton.CertificateTypingSkeleton CertificateSkeletonPackets.CertificateSkeletonPackets
  CertificateSkeletonViews.CertificateSkeletonViews CertificateSkeletonTransport.CertificateSkeletonTransport
  CertificateSkeletonPacketCost.CertificateSkeletonPacketCost CertificateSkeletonEndpointCost.CertificateSkeletonEndpointCost
  CertificateSkeletonRawBounds.CertificateSkeletonRawBounds CertificateParallelTraces.CertificateParallelTraces.

Definition product_run {n} (p : Certificate n) := build1
  (fun q=>match q with ProductRule _ _ a b p q=>Some (a,(b,(p,q)))|_=>None end) (head_run p).
Definition lambda_run {n} (p : Certificate n) := build1
  (fun q=>match q with AbstractionRule _ _ C a p q=>Some (a,(C,(p,q)))|_=>None end) (head_run p).
Definition application_run {n} (p : Certificate n) := build1
  (fun q=>match q with ApplicationRule _ _ A B p q=>Some (A,(B,(p,q)))|_=>None end) (head_run p).
Lemma product_value n (p : Certificate n) : fst (product_run p)=product_fields p.
Proof. unfold product_run,build1,product_fields; cbn [fst]; rewrite head_value; reflexivity. Qed.
Lemma lambda_value n (p : Certificate n) : fst (lambda_run p)=lambda_fields p.
Proof. unfold lambda_run,build1,lambda_fields; cbn [fst]; rewrite head_value; reflexivity. Qed.
Lemma application_value n (p : Certificate n) : fst (application_run p)=application_fields p.
Proof. unfold application_run,build1,application_fields; cbn [fst]; rewrite head_value; reflexivity. Qed.

Fixpoint run {n} (s : instruction n) : Ctx nat n->Certificate n->option (Certificate n)*nat :=
  match s in instruction k return Ctx nat k->Certificate k->option (Certificate k)*nat with
  | Stay _=>fun G p=>build1 (@Some _) (strip_run p)
  | Product a b=>fun G p=>
      let ar:=endpoints a in let br:=endpoints b in let tr:=type_run p in let vr:=product_run p in
      let w:=8+snd ar+snd br+snd tr+snd vr in
      match stored p,fst vr with
      | Some (r,pc),Some (i,(j,(pa,pb)))=>
          let qa:=run a G pa in let qb:=run b (G & fst (fst ar)) pb in
          match fst qa,fst qb with
          | Some qa',Some qb'=>
              let changed:=change_binder_run G (fst (fst ar)) (snd (fst ar)) i pa qb' in
              let cr:=strip_run pc in
              (Some (convert (Π (snd (fst ar)) (snd (fst br))) (𝓤 (Nat.max (S i) j)) (fst tr) r
                (ProductRule (snd (fst ar)) (snd (fst br)) i j qa' (fst changed)) (fst cr)),
                w+12+snd qa+snd qb+snd changed+snd cr)
          | _,_=>(None,w+2+snd qa+snd qb) end
      | _,_=>(None,w) end
  | Lambda a b=>fun G p=>
      let ar:=endpoints a in let br:=endpoints b in let tr:=type_run p in let vr:=lambda_run p in
      let w:=8+snd ar+snd br+snd tr+snd vr in
      match stored p,fst vr with
      | Some (r,pc),Some (i,(C,(pa,pb)))=>
          let qa:=run a G pa in let qb:=run b (G & fst (fst ar)) pb in
          match fst qa,fst qb with
          | Some qa',Some qb'=>
              let changed:=change_binder_run G (fst (fst ar)) (snd (fst ar)) i pa qb' in
              let cr:=strip_run pc in
              (Some (convert (lam (snd (fst ar)) (snd (fst br))) (Π (snd (fst ar)) C) (fst tr) r
                (AbstractionRule (snd (fst ar)) (snd (fst br)) C i qa' (fst changed)) (fst cr)),
                w+12+snd qa+snd qb+snd changed+snd cr)
          | _,_=>(None,w+2+snd qa+snd qb) end
      | _,_=>(None,w) end
  | Application f u=>fun G p=>
      let fr:=endpoints f in let ur:=endpoints u in let tr:=type_run p in let vr:=application_run p in
      let w:=8+snd fr+snd ur+snd tr+snd vr in
      match stored p,fst vr with
      | Some (r,pc),Some (A,(B,(pf,pu)))=>
          let qf:=run f G pf in let qu:=run u G pu in
          match fst qf,fst qu with
          | Some qf',Some qu'=>
              let bt:=substCosted B (snd (fst ur)) in let cr:=strip_run pc in
              (Some (convert (app (snd (fst fr)) (snd (fst ur))) (fst bt) (fst tr) r
                (ApplicationRule (snd (fst fr)) (snd (fst ur)) A B qf' qu') (fst cr)),
                w+12+snd qf+snd qu+snd bt+snd cr)
          | _,_=>(None,w+2+snd qf+snd qu) end
      | _,_=>(None,w) end
  | Beta Ann b u=>fun G p=>
      let br:=endpoints b in let ur:=endpoints u in let tr:=type_run p in let vr:=application_run p in
      let w:=8+snd br+snd ur+snd tr+snd vr in
      match stored p,fst vr with
      | Some (r,pc),Some (A,(B,(pf,pu)))=>
          let lr:=lambda_run pf in
          match fst lr with
          | Some (i,(C,(pa,pb)))=>
              let qb:=run b (G & Ann) pb in let qu:=run u G pu in
              match fst qb,fst qu with
              | Some qb',Some qu'=>
                  let ar:=strip_run pa in let cr:=strip_run pc in
                  let sr:=substitute_run G (snd (fst ur)) qb'
                    (convert (snd (fst ur)) A Ann i qu' (fst ar)) in
                  let bt:=substCosted (snd (fst br)) (snd (fst ur)) in
                  let ct:=substCosted C (snd (fst ur)) in
                  (Some (convert (fst bt) (fst ct) (fst tr) r (fst sr) (fst cr)),
                    w+16+snd lr+snd qb+snd qu+snd ar+snd cr+snd sr+snd bt+snd ct)
              | _,_=>(None,w+2+snd lr+snd qb+snd qu) end
          | None=>(None,w+snd lr) end
      | _,_=>(None,w) end
  end.

Theorem run_value n (s : instruction n) : forall G p,fst (run s G p)=visit s G p.
Proof.
  induction s as [n t|n a IHa b IHb|n a IHa b IHb|
    n f IHf u IHu|n Ann b IHb u IHu]; intros G p; cbn [run visit build1 fst].
  - rewrite strip_value; reflexivity.
  - rewrite !endpoints_value,type_value,product_value; cbn [fst snd].
    destruct (stored p) as [[r pc]|],(product_fields p) as [[i [j [pa pb]]]|]; cbn [fst]; try reflexivity.
    rewrite IHa,IHb; destruct (visit a G pa) as [qa|] eqn:EA,
      (visit b (G & source a) pb) as [qb|] eqn:EB; cbn [fst]; try reflexivity.
    rewrite change_binder_value,strip_value,(visit_closed _ _ _ _ _ EB); reflexivity.
  - rewrite !endpoints_value,type_value,lambda_value; cbn [fst snd].
    destruct (stored p) as [[r pc]|],(lambda_fields p) as [[i [C [pa pb]]]|]; cbn [fst]; try reflexivity.
    rewrite IHa,IHb; destruct (visit a G pa) as [qa|] eqn:EA,
      (visit b (G & source a) pb) as [qb|] eqn:EB; cbn [fst]; try reflexivity.
    rewrite change_binder_value,strip_value,(visit_closed _ _ _ _ _ EB); reflexivity.
  - rewrite !endpoints_value,type_value,application_value; cbn [fst snd].
    destruct (stored p) as [[r pc]|],(application_fields p) as [[A [B [pf pu]]]|]; cbn [fst]; try reflexivity.
    rewrite IHf,IHu; destruct (visit f G pf),(visit u G pu); cbn [fst]; try reflexivity.
    rewrite substCosted_correct,strip_value; reflexivity.
  - rewrite !endpoints_value,type_value,application_value; cbn [fst snd].
    destruct (stored p) as [[r pc]|],(application_fields p) as [[A [B [pf pu]]]|]; cbn [fst]; try reflexivity.
    rewrite lambda_value; destruct (lambda_fields pf) as [[i [C [pa pb]]]|]; cbn [fst]; try reflexivity.
    rewrite IHb,IHu; destruct (visit b (G & Ann) pb) as [qb|] eqn:EB,
      (visit u G pu) as [qu|] eqn:EU; cbn [fst]; try reflexivity.
    rewrite !substCosted_correct,substitute_value,!strip_value.
    cbn [convert strip]; rewrite (visit_closed _ _ _ _ _ EB),(visit_closed _ _ _ _ _ EU),strip_idempotent;
      reflexivity.
Qed.

End CertificateSkeletonExecution.
Print Assumptions CertificateSkeletonExecution.run_value.
