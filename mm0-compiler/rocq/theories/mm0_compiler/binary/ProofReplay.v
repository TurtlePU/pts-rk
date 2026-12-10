From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat micromega.Lia.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require Import Raw Symbols Machine Arena Ledger CallReplay.
From PTSrk.MM0Compiler.Binary Require Emit Intern Physical Templates DeltaReplay Grounding RawRules.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness.
Local Open Scope bool_scope.

(** The proof on top of the stack uses the requested spelling. The cached
    proof may still point to a definitionally equal declaration spelling. *)
Definition issued cs i a t s out w b st := exists z d j p,
  valid cs out z d /\ extends w z /\ growth (S i) b d /\ found d i j a /\ at_key z t p /\
  segment s out w z st (proof j p::st) (calls b) (answers b) (calls d) (answers d).

Definition produces cs i a := forall height target s out w b st, i<height ->
  Templates.denotes target (judgment a) -> valid cs s w b ->
  Emit.derive height Emit.bound cs i target s=Some out -> issued cs i a target s out w b st.
Definition prior_ok cs i prior := forall j a, Ground.row_at i prior j=Some a -> produces cs j a.

Lemma visit cs i prior k c hs goals ids s out w b st :
  prior_ok cs i prior -> i<=k -> valid cs s w b ->
  Forall2 (fun t a=>Templates.denotes (instantiate (args c) t) (judgment a)) hs goals ->
  Ground.matches i prior ids goals=true ->
  Emit.visit (Emit.derive k Emit.bound cs) (args c) i hs ids s=Some out ->
  exists z d ps, valid cs out z d /\ extends w z /\ growth i b d /\
    premises_at z d ids (map (instantiate (args c)) hs) goals ps /\
    segment s out w z st (rev (map tag ps)++st) (calls b) (answers b) (calls d) (answers d).
Proof.
  intros IH K V Fields. revert ids s w b st V; induction Fields as [|t a ts goals H More Rec];
    intros [|j ids] s w b st V M E; cbn [Ground.matches] in M; try discriminate.
  - injection E as <-; exists w,b,[]; split; auto; split; [apply extends_refl|].
    split; [apply fixed|]. split; [constructor|apply idle].
  - destruct (Ground.row_at i prior j) as [old|] eqn:J; [|discriminate].
    destruct (Ground.atom_eq old a) as [->|]; [|discriminate].
    assert (L:j<i) by (unfold Ground.row_at in J; destruct (Nat.ltb j i) eqn:B;
      [now apply Nat.ltb_lt|discriminate]).
    cbn [Emit.visit] in E; rewrite (proj2 (Nat.ltb_lt _ _) L) in E.
    destruct (Emit.derive _ _ _ _ _ _) as [mid|] eqn:D; [|discriminate].
    destruct (IH _ _ J k _ _ _ w b st ltac:(lia) H V D)
      as [v [bs [h [p [C [G [Gr [F [T R]]]]]]]]].
    destruct (Rec _ _ _ _ (proof h p::st) C M E) as [z [d [qs [C' [G' [Gr' [Q R']]]]]]].
    exists z,d,((h,p)::qs); split; auto; split; [eapply extends_trans; eauto|].
    split; [eapply later; [eapply widen; [|exact Gr]; lia|exact Gr']|].
    split; [constructor; eauto using key_grow,found_grow|].
    cbn [map rev]; rewrite <-app_assoc; eapply compose; [exact R|exact R'].
Qed.

Definition body k cs i c r s :=
  match Emit.lookup Nat.eqb i (Emit.proofs s) with
  | Some slot=>Some (Emit.reference slot s)
  | None=>match Emit.visit (Emit.derive k Emit.bound cs) (args c) i (assumptions r) (Ground.refs c) s with
    | Some t=>match Emit.expressions (args c) t with
      | Some u=>match Emit.expression (head c r) u with
        | Some v=> Some (save i (Ground.rule_id c) v) |None=>None end
      |None=>None end |None=>None end end.

Lemma body_run cs i prior k c r name s out w b st :
  prior_ok cs i prior -> i<=k -> valid cs s w b -> nth_error cs i=Some c ->
  nth_error RawRules.rules (Ground.rule_id c)=Some r -> nth_error all_axioms (Ground.rule_id c)=Some name ->
  let decl:=axiom_rule name in let a:=inst c (conclusion decl) in
  parameters r=length (variables decl) -> arguments_sorted [] (Ground.actuals c) (variables decl)=true ->
  Templates.denotes (head c r) (judgment a) ->
  Forall2 (fun t g=>Templates.denotes (instantiate (args c) t) (judgment g)) (assumptions r) (map (inst c) (premises decl)) ->
  Ground.matches i prior (Ground.refs c) (map (inst c) (premises decl))=true ->
  body k cs i c r s=Some out -> issued cs i a (head c r) s out w b st.
Proof.
  intros IH K V O R N decl a Params Sorted [Ready Value] F M. unfold body.
  rewrite (indices _ _ _ _ V). destruct (Emit.lookup _ _ _) as [h|] eqn:H.
  - intros [= <-]. destruct (lookup_some _ _ _ H) as [j [v [B [I Slot]]]].
    destruct (stored _ _ _ _ V _ _ B) as [S [T [Src A]]].
    rewrite I in Src; unfold src_head in Src; rewrite O,R in Src; injection Src as E.
    change (head c r=spelling v) in E; rewrite <-E in A,T; rewrite Value in A; injection A as Eq.
    exists w,b,j,(pointer v); split; [eapply transport; [exact V|apply Intern.emit_coherent; exact (memory _ _ _ _ V)|apply extends_refl|reflexivity]|].
    split; [apply extends_refl|]. split; [apply fixed|]. split; [exists v; auto|].
    split; [exact T|]. apply single with (cmd:=(18%N,N.of_nat h)); [reflexivity|].
    unfold execute; cbn [load heap]; now rewrite Nat2N.id,<-Slot,S.
  - destruct (Emit.visit _ _ _ _ _ _) as [mid|] eqn:Vs; [|discriminate].
    destruct (Emit.expressions _ _) as [u|] eqn:Es; [|discriminate].
    destruct (Emit.expression _ _) as [v|] eqn:Hd; [|discriminate]. intros [= <-].
    destruct (visit _ _ _ _ _ _ _ _ _ _ _ _ st IH K V F M Vs)
      as [z [d [hs [Cv [G [Gr [P Run]]]]]]].
    pose proof Sorted as L; apply arguments_sorted_exact in L.
    assert (Prepared: Forall prepared (args c)).
    { unfold args; clear -L; induction L; cbn; constructor; auto; exact (proj1 (Templates.canonical _ _ H)). }
    set (pending:=rev (map tag hs)++st).
    destruct (Intern.sequence (args c)
      (fun x X=>Intern.expression x (proj1 (Forall_forall _ _) Prepared x X)) mid z pending
      (calls d) (answers d) (memory _ _ _ _ Cv)) as [u' [z1 [ps [U [C1 [[G1 _] [Keys [Pr Urun]]]]]]]].
    rewrite Es in U; injection U as <-.
    destruct (Intern.expression _ Ready u z1 (rev (map expr ps)++pending) (calls d) (answers d) C1)
      as [v' [z2 [p [W [C2 [[G2 _] [J [Pr' Wrun]]]]]]]].
    rewrite Hd in W; injection W as <-.
    pose proof (transport _ _ _ _ _ _ Cv C1 G1 Pr) as V1.
    pose proof (transport _ _ _ _ _ _ V1 C2 G2 Pr') as V2.
    destruct (send cs v z2 d i c r name hs ps p st V2
      (after_children _ _ _ Gr (proj1 (lookup_none _ _) H)) O R N Params Sorted
      (premises_grow _ _ i _ _ _ _ _ _ (extends_trans _ _ _ G1 G2) (fixed _ _) P)
      ltac:(eapply grow_list; [|exact Keys]; eauto using key_grow) J Value) as [Last [Found Sent]].
    do 2 eexists; exists (length d),p; split; [exact Last|].
    split; [eapply extends_trans; [exact G|]; eapply extends_trans; [exact G1|];
      eapply extends_trans; [exact G2|apply push_ext]|].
    split; [eapply later; [eapply widen; [|exact Gr]; lia|]; match goal with |- growth _ _ (?r::_) => exists [r] end; split; [reflexivity|constructor;[cbn;lia|constructor]]|].
    split; [exact Found|]. split; [exact J|]. eapply compose; [exact Run|].
    eapply compose; [exact Urun|]. eapply compose; [exact Wrun|exact Sent].
Qed.

Lemma atom_located s w t p a : coherent s w -> at_key w t p -> meaning_of t=Some (judgment a) ->
  atom_at (pool w) p=Some a.
Proof. intros C K A. destruct (physical _ _ C _ _ K) as [id [xs [ps [v [_ [N [_ M]]]]]]].
  rewrite A in M; injection M as <-; unfold atom_at; now rewrite N. Qed.

Lemma from_step cs i prior c a : nth_error cs i=Some c -> prior_ok cs i prior ->
  Ground.step i prior c=Some a -> produces cs i a.
Proof.
  intros O IH; unfold Ground.step.
  destruct (nth_error all_axioms _) as [name|] eqn:N; [|discriminate].
  destruct (_ && _) eqn:Checked; [|discriminate]. intros [= <-].
  apply Bool.andb_true_iff in Checked as [Sorted M].
  destruct (Grounding.entry _ _ N) as [r [R [Params _]]].
  destruct (Physical.aligned_at _ _ _ Templates.rule_sorts _ _ N) as [r' [R' [F Hs]]].
  rewrite R in R'; injection R' as <-.
  set (a:=inst c (conclusion (axiom_rule name))).
  pose proof (Templates.realize_source _ _ Sorted) as Env.
  pose proof (Templates.instantiate_typed _ _ _ Env _ _ F) as Con.
  change (Templates.denotes (head c r) (judgment a)) in Con.
  assert (Fields:Forall2 (fun t g=>Templates.denotes (instantiate (args c) t) (judgment g))
    (assumptions r) (map (inst c) (premises (axiom_rule name)))).
  { clear -Env Hs; induction Hs; cbn [map]; constructor; auto.
    exact (Templates.instantiate_typed _ _ _ Env _ _ H). }
  intros [|k] target s out w b st K Target V; [lia|].
  assert (Body: forall s out w b st, valid cs s w b -> body k cs i c r s=Some out ->
    issued cs i a (head c r) s out w b st).
  { intros s0 out0 w0 b0 st0 H D; exact (body_run cs i prior k c r name s0 out0 w0 b0 st0 IH ltac:(lia) H O R N Params Sorted Con Fields M D). }
  change (Templates.denotes target (judgment a)) in Target.
  cbn [Emit.derive]; rewrite O,R; fold (args c) (head c r).
  destruct (Raw.equal target (head c r)) eqn:Eq; cbn [negb].
  - apply Raw.equal_sound in Eq; subst target.
    change (match body k cs i c r s with Some v=>Some v |None=>None end=Some out -> issued cs i a (head c r) s out w b st).
    destruct (body _ _ _ _ _ _) eqn:E; intros [= <-]; now apply Body.
  - destruct (Intern.expression target (proj1 Target) s w st (calls b) (answers b) (memory _ _ _ _ V))
      as [mid [v [p [W [Cv [[G _] [T [P Rn]]]]]]]]; rewrite W.
    change (match body k cs i c r mid with Some t=>Emit.convert (Emit.bound target (head c r)) target (head c r) (Emit.emit 23 0 t)
      |None=>None end=Some out -> issued cs i a target s out w b st).
    destruct (body _ _ _ _ _ _) as [done_|] eqn:B; [|discriminate]; intro Cast.
    destruct (Body _ _ _ _ (expr p::st) (transport _ _ _ _ _ _ V Cv G P) B)
      as [z [d [j [q [Cz [G' [Gr [Fd [Loc Run]]]]]]]]].
    pose proof (memory _ _ _ _ Cz) as C.
    pose proof (key_grow _ _ _ _ G' T) as T'.
    assert (Step: segment done_ (Emit.emit 23 0 done_) z z (proof j q::expr p::st)
      (obligation p::expr q::proof j p::st) (calls d) (answers d) (calls d) (answers d)).
    { apply single with (cmd:=(23%N,0%N)); [reflexivity|]. unfold execute; cbn [load stack nodes].
      rewrite (atom_located _ _ _ _ _ C T' (proj2 Target)); cbn [bind].
      rewrite (atom_located _ _ _ _ _ C Loc (proj2 Con)); cbn [bind].
      destruct (Ground.atom_eq a a); [reflexivity|congruence]. }
    destruct (DeltaReplay.convert _ target (head c r) _ _ z p q (proof j p::st) (calls d) (answers d)
      (Intern.emit_coherent _ _ _ _ C) (proj1 Target) (proj1 Con) T' Loc Cast) as [z' [C' [G'' [P' R']]]].
    exists z',d,j,p; split; [eapply transport; [exact Cz|exact C'|exact G''|exact P']|].
    split; [eapply extends_trans;[exact G|];eapply extends_trans;eauto|].
    split; auto; split; auto. split; [exact (key_grow _ _ _ _ G'' T')|].
    eapply compose; [exact Rn|]; eapply compose; [exact Run|]; eapply compose; eauto.
Qed.

Lemma extend cs i prior c a : nth_error cs i=Some c -> prior_ok cs i prior ->
  Ground.step i prior c=Some a -> prior_ok cs (S i) (a::prior).
Proof.
  intros C H Step j b E. destruct (Nat.lt_trichotomy j i) as [L|[->|L]].
  - apply H. unfold Ground.row_at in *. rewrite (proj2 (Nat.ltb_lt _ _) L).
    rewrite (proj2 (Nat.ltb_lt j (S i)) ltac:(lia)) in E.
    replace (S i-S j) with (S (i-S j)) in E by lia. exact E.
  - unfold Ground.row_at in E; rewrite (proj2 (Nat.ltb_lt i (S i)) ltac:(lia)), Nat.sub_diag in E.
    injection E as <-; eapply from_step; eauto.
  - unfold Ground.row_at in E; rewrite (proj2 (Nat.ltb_ge j (S i)) ltac:(lia)) in E; discriminate.
Qed.

Lemma reached cs tail prefix prior root a : cs=prefix++tail ->
  prior_ok cs (length prefix) prior -> Ground.replay_from (length prefix) prior tail root=Some a ->
  produces cs root a.
Proof.
  revert prefix prior; induction tail as [|c rest IH]; intros prefix prior Eq H R.
  - now apply H.
  - cbn [Ground.replay_from] in R.
    destruct (Ground.step _ _ _) as [v|] eqn:S; [|discriminate].
    apply (IH (prefix++[c]) (v::prior)); [now rewrite <-app_assoc| |];
      rewrite length_app; cbn [length]; rewrite Nat.add_1_r; auto.
    apply (extend cs _ prior c v); [rewrite Eq,nth_error_app2,Nat.sub_diag; auto|exact H|exact S].
Qed.
Print Assumptions reached.
