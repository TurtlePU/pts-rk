(** A typed simultaneous replacement of a normal form can be priced before
    running its hereditary worker. The computed subject, its classifier and
    the sibling argument all start at the same incoming digit. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith NArith.Nnat PArith.Pnat Bool.Bool Lia.
From PTSrk Require Import Syntax Context Typing Ranks Preservation Reduction Confluence.
From PTSrk.NormalizationComplexity Require Import Greedy Rank Bounds RedexRanks Safety Morphisms Descent Runtime Literals.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticTreeCodes CertificateMassEncoding
 ReadbackTreeCodeEnvelope ElementaryTowerEnvelopes NormalizedAssemblyBounds NormalizedNativeProfile
 NormalizedTypeJudgments NormalizedTypeStructure NormalTypeEnvironments NormalizedEnvironmentSafety
 NormalFormAlgebra NormalTypeSubstitutionReadback NormalizedHereditarySubstitution.
Module WorkerBodyParallelSiblings.
Import RankEstimate NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
 NormalTypeEnvironments.NormalTypeEnvironments NormalizedEnvironmentSafety.NormalizedEnvironmentSafety
 NormalizedNativeProfile.NormalizedNativeProfile NormalFormAlgebra.NormalFormAlgebra
 NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
 ElementaryTowerEnvelopes.ElementaryTowerEnvelopes NormalizedAssemblyBounds.NormalizedAssemblyBounds.
Local Abbreviation enc := ArithmeticTreeCodes.ArithmeticTreeCodes.encode.
Local Abbreviation pair := ArithmeticTreeCodes.ArithmeticTreeCodes.pair.
Definition number {n} (t:Term nat n):=enc (encode_term t).

Lemma pair_sum x y : S (x+y)<=pair x y.
Proof. unfold pair;nia. Qed.
Lemma pos_label p : Pos.to_nat p<=enc (encode_positive p).
Proof.
 induction p;cbn [encode_positive ArithmeticTreeCodes.ArithmeticTreeCodes.encode ArithmeticTreeCodes.ArithmeticTreeCodes.tag_number];
 rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;unfold pair;try reflexivity;nia.
Qed.
Lemma label n : n<=enc (encode_nat n).
Proof.
 unfold encode_nat;pose proof (Nat2N.id n) as E.
 destruct (N.of_nat n) as [|p];rewrite <-E;[apply Nat.le_refl|apply pos_label].
Qed.
Lemma fields n (t:Term nat n) : nodes t<=number t /\ maxRankLiteral t<=number t.
Proof.
 induction t as [n rank|n a IHa b IHb|n idx|n a IHa b IHb|n a IHa b IHb];
 unfold number in *;cbn [nodes maxRankLiteral encode_term ArithmeticTreeCodes.ArithmeticTreeCodes.encode].
 - pose proof (pair_sum (ArithmeticTreeCodes.ArithmeticTreeCodes.tag_number TSort) (enc (encode_nat rank)));
   pose proof (label rank);lia.
 - pose proof (pair_sum (enc (encode_term a)) (enc (encode_term b))).
   pose proof (pair_sum (ArithmeticTreeCodes.ArithmeticTreeCodes.tag_number TPi) (pair (enc (encode_term a)) (enc (encode_term b))));lia.
 - pose proof (pair_sum (ArithmeticTreeCodes.ArithmeticTreeCodes.tag_number TVar) (enc (encode_nat (fin_number idx))));lia.
 - pose proof (pair_sum (enc (encode_term a)) (enc (encode_term b))).
   pose proof (pair_sum (ArithmeticTreeCodes.ArithmeticTreeCodes.tag_number TLam) (pair (enc (encode_term a)) (enc (encode_term b))));lia.
 - pose proof (pair_sum (enc (encode_term a)) (enc (encode_term b))).
   pose proof (pair_sum (ArithmeticTreeCodes.ArithmeticTreeCodes.tag_number TApp) (pair (enc (encode_term a)) (enc (encode_term b))));lia.
Qed.

Lemma reduct_of_normal n (t u:Term nat n) : normalb t=true -> reduces_to nat n t u -> t=u.
Proof. intros H P;destruct P;[reflexivity|exfalso;eapply normalb_sound;eassumption]. Qed.

Section Replacement.
Context {k n} (G:Ctx nat k) (D:Ctx nat n) r (sigma:Fin k->Term nat n)
 (WG:wf G) (WD:wf D) (E:Environment r G D sigma).
Theorem comparison t T (P:@Typing.typ nat RankSorts k G t T) (N:normalb t=true) :
 normalb (rounds r (replace sigma t))=true /\
 forall v,replace_nf r t sigma=Some v -> v=rounds r (replace sigma t).
Proof.
 destruct (proj1 original_typing _ _ WG) as [GW];destruct (proj1 original_typing _ _ WD) as [DW].
 pose proof (normal_environment_typed _ _ _ _ _ _ WG E) as ES.
 pose proof (safe_replace t G T _ D sigma r GW DW P ES
   (normal_environment_safe _ _ _ _ _ _ WG WD E) (normal_rank_safe _ _ N _ _)) as HS.
 assert (PT:@Typing.typ nat RankSorts n D (replace sigma t) (replace sigma T)) by (eapply typing_replace;eassumption).
 pose proof (bounded_rounds_normal r D _ _ DW PT (safe_to_bound _ _ _ HS)) as H.
 split;[exact H|]. intros v EV.
 pose proof (replacement_normal _ _ _ _ _ _ N (environment_normal _ _ _ _ E) EV) as HV.
 pose proof (readback_reduces _ _ _ _ (replacement_readback _ _ _ _ _ _ N (environment_normal _ _ _ _ E) EV)) as RV.
 destruct (step_diamond _ _ _ RV (rounds_sound r (replace sigma t))) as [w [L R]].
 transitivity w;[eapply reduct_of_normal;eassumption|symmetry;eapply reduct_of_normal;eassumption].
Qed.

Definition limit R h:=cap R (h+r+44).
Theorem price R h t T (P:@Typing.typ nat RankSorts k G t T) v :
 normalb t=true -> replace_nf r t sigma=Some v -> n<=cap R h -> number t<=cap R h ->
 (forall i,number (sigma i)<=cap R h) -> number v<limit R h.
Proof.
 intros N Hv Hn Ht Hi;rewrite (proj2 (comparison t T P N) v Hv).
 set (t0:=replace sigma t);set (v0:=rounds r t0).
 assert (sizes:nodes t0<=cap R h*cap R h).
 { unfold t0;eapply Nat.le_trans;[eapply nodes_replace with (bound:=cap R h);
     [pose proof (cap_seed R h);lia|intros i;pose proof (fields _ (sigma i));specialize (Hi i);lia]|].
   apply Nat.mul_le_mono_r;pose proof (fields _ t);lia. }
 assert (lits:maxRankLiteral v0<=cap R h).
 { unfold v0;eapply Nat.le_trans;[apply literal_reduction,rounds_sound|].
   eapply literal_replace;[pose proof (fields _ t);lia|intro i;pose proof (fields _ (sigma i));specialize (Hi i);lia]. }
 set (j:=h+r+16).
 assert (small:cap R h<=cap R j) by (apply cap_mono;unfold j;lia).
 assert (bound:nodes v0<=cap R j).
 { unfold v0;eapply Nat.le_trans;[apply rounds_size|];unfold j,cap;rewrite (Nat.add_comm h r),<-Nat.add_assoc,tower_composition.
   apply tower_monotone;pose proof (cap_square R h);unfold cap in *;lia. }
 pose proof (CertificateMassEncoding.CertificateMassEncoding.term_code_cap _ v0 (cap R j) (2*cap R j)
    ltac:(lia) ltac:(lia)) as ST.
 assert (size:code_size (encode_term v0)<=3*(3*cap R j+1)*(2*cap R j)) by nia.
 eapply Nat.lt_le_trans;[exact (ReadbackTreeCodeEnvelope.ReadbackTreeCodeEnvelope.tree_bound _ _ size)|].
 pose (x:=ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.Input 0).
 pose (sz:=Product (Product (Constant 3) (Sum (Product (Constant 3) x) (Constant 1))) (Product (Constant 2) x)).
 pose (e:=Power (Constant 2) (Product (Constant 6) (Power (Constant 4) sz))).
 replace (limit R h) with (cap R (j+28)) by (unfold limit,j;f_equal;lia).
 exact (cap_expression e R j (fun _=>cap R j) (fun _=>Nat.le_refl _) ltac:(change (6<=R+128);lia)).
Qed.
End Replacement.

Lemma child_numbers n (tag:StructuralCodes.tag) (f:Term nat n) {m} (u:Term nat m) H :
 pair (ArithmeticTreeCodes.ArithmeticTreeCodes.tag_number tag) (pair (number f) (number u))<H ->
 number f<H /\ number u<H.
Proof.
 intros HF;pose proof (pair_sum (number f) (number u)).
 pose proof (pair_sum (ArithmeticTreeCodes.ArithmeticTreeCodes.tag_number tag) (pair (number f) (number u)));lia.
Qed.

(** One small-digit estimate for the three actual computed operands, including
    the classifier in its extended context. The source classifier and environment
    are read before traversal. No future worker values bound any premise. *)
Theorem generated k n (G:Ctx nat k) (D:Ctx nat n) r sigma (WD:wf D) (E:Environment r G D sigma)
 f u A B (PF:typ G f (Π A B)) (PU:typ G u A) Ann body R h :
 normalb (app f u)=true -> replace_nf r f sigma=Some (lam Ann body) ->
 n<=cap R h -> number (app f u)<=cap R h -> number (Π A B)<=cap R h ->
 (forall i,number (sigma i)<=cap R h) ->
 exists U A' B' (QF:typ D (lam Ann body) (Π A' B')) (QU:typ D U A'),
 replace_nf r u sigma=Some U /\ replace_nf r A sigma=Some A' /\ replace_nf r B (transpose sigma)=Some B' /\
 lam Ann body=rounds r (replace sigma f) /\ U=rounds r (replace sigma u) /\
 Π A' B'=rounds r (replace sigma (Π A B)) /\
 number (lam Ann body)<limit r R h /\ number (Π A' B')<limit r R h /\ number U<limit r R h /\
 number body<limit r R h /\ number B'<limit r R h /\ number A'<limit r R h.
Proof.
 intros N EF Hn terms product images;change (normalb f && normalb u && negb (isLambda f)=true) in N.
 repeat rewrite andb_true_iff in N;destruct N as [[NF NU] head].
 pose (WG:=context_of_typ PF).
 pose proof (type_normal _ _ _ _ PF) as NP.
 destruct (hereditary r _ _ _ _ PF NF _ _ _ WD E) as (F & T & FF & FT & [QF] & _).
 rewrite EF in FF;injection FF as <-.
 change (match replace_nf r A sigma,replace_nf r B (transpose sigma) with
  |Some A',Some B'=>Some (Π A' B')|_,_=>None end=Some T) in FT.
 destruct (replace_nf r A sigma) as [A'|] eqn:EA;[|discriminate].
 destruct (replace_nf r B (transpose sigma)) as [B'|] eqn:EB;[|discriminate].
 injection FT as <-.
 assert (EP:replace_nf r (Π A B) sigma=Some (Π A' B')).
 { change (match replace_nf r A sigma,replace_nf r B (transpose sigma) with
  |Some A',Some B'=>Some (Π A' B')|_,_=>None end=Some (Π A' B'));rewrite EA,EB;reflexivity. }
 destruct (hereditary r _ _ _ _ PU NU _ _ _ WD E) as (U & AT & EU & EAT & [QU] & _).
 rewrite EA in EAT;injection EAT as <-.
 pose proof (typed_original _ _ _ _ PF) as PFO;pose proof (typed_original _ _ _ _ PU) as PUO.
 destruct (proj1 original_typing _ _ WG) as [GW];destruct (type_is_correct _ _ PFO GW) as [a PPO].
 pose proof (child_numbers _ TApp f u (S (cap R h)) ltac:(change (number (app f u)<S (cap R h));lia)) as [Hf Hu].
 pose proof (price G D r sigma WG WD E R h _ _ PFO _ NF EF Hn ltac:(lia) images) as Fbound.
 pose proof (price G D r sigma WG WD E R h _ _ PUO _ NU EU Hn ltac:(lia) images) as Ubound.
 pose proof (price G D r sigma WG WD E R h _ _ PPO _ NP EP Hn product images) as Pbound.
 pose proof (child_numbers _ TLam Ann body _ Fbound) as [_ Hb].
 pose proof (child_numbers _ TPi A' B' _ Pbound) as [HA HB].
 exists U,A',B',QF,QU;repeat split;try assumption;try reflexivity.
 - apply (proj2 (comparison G D r sigma WG WD E _ _ PFO NF));exact EF.
 - apply (proj2 (comparison G D r sigma WG WD E _ _ PUO NU));exact EU.
 - apply (proj2 (comparison G D r sigma WG WD E _ _ PPO NP));exact EP.
Qed.
End WorkerBodyParallelSiblings.
Print Assumptions WorkerBodyParallelSiblings.comparison.
Print Assumptions WorkerBodyParallelSiblings.price.
Print Assumptions WorkerBodyParallelSiblings.generated.
