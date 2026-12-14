From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat micromega.Lia.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms MM0GuardedSyntaxAlgebra.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require Import Raw Symbols Machine Unification Arena.
From PTSrk.MM0Compiler.Binary Require Physical Templates Intern Emit Depth RawRules Tables.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms.
Local Open Scope bool_scope.

Lemma located s w id xs p : coherent s w -> at_key w (Raw.node id xs) p ->
  exists ps v, nth_error (pool w) p=Some (Node id ps v) /\
  Forall2 (at_key w) xs ps /\ meaning_of (Raw.node id xs)=Some v.
Proof. intros C K; destruct (physical _ _ C _ _ K) as [j [ys [ps [v [E [L [M N]]]]]]].
  injection E as <- <-; eauto. Qed.

Lemma value_refl v : same_value v v=true.
Proof. destruct v as [x|a]; cbn [same_value]; [destruct (MM0GuardedSyntaxAlgebra.expr_eq_dec x x)|
  destruct (Ground.atom_eq a a)]; congruence. Qed.

Lemma is_definition id t : RawRules.definition id=Some t ->
  (((9 <=? id) && (id <=? 18)) || ((25 <=? id) && (id <=? 30)))%N=true.
Proof. unfold RawRules.definition; destruct id as [|p]; [discriminate|].
  repeat match goal with |- context [match ?p with xI _ => _ | _ => _ end] => destruct p end;
  try discriminate; reflexivity. Qed.

Lemma unfold_step s w t u p q r st cs rs :
  coherent s w -> prepared t -> at_key w t p -> at_key w u r -> Depth.unfold_head t=Some u ->
  segment s (Emit.emit 27 0 s) w w (expr r::obligation p::expr q::st)
    (obligation r::expr q::st) cs rs cs rs.
Proof.
  intros C T K U D. inversion T as [id xs es v P M E]; subst.
  cbn [Depth.unfold_head] in D. destruct (RawRules.definition id) as [body|] eqn:Def; [|discriminate].
  injection D as <-.
  destruct (located _ _ _ _ _ C K) as [ps [a [N [L V]]]].
  destruct (physical _ _ C _ _ U) as [j [ys [qs [b [Shape [N' [L' V']]]]]]].
  pose proof (Templates.unfold_ready (Raw.node id xs) (instantiate xs body) a ltac:(cbn [Depth.unfold_head];rewrite Def; reflexivity)
    (conj T V)) as [_ B]. rewrite V' in B; injection B as <-.
  assert (Len:length (inputs id)=length xs).
  { unfold expansion in E. destruct (arguments_sorted [] es (inputs id)) eqn:A; [|discriminate].
    apply arguments_sorted_exact,Forall2_length in A; apply Forall2_length in M; lia. }
  assert (check:Unification.check true (N.to_nat id) (pool w) ps r []=true).
  { apply (Physical.checked true (N.to_nat id) xs body [] w s); auto.
    rewrite <-Len; now apply Physical.each_definition. }
  apply single with (cmd:=(27%N,0%N)); [reflexivity|]. unfold execute; cbn [load stack nodes].
  rewrite N; cbn [bind]; rewrite N'; cbn [bind symbol children value].
  rewrite (is_definition _ _ Def),value_refl,check; reflexivity.
Qed.

Definition solved s out w st cs rs p q := exists z, coherent out z /\ extends w z /\
  Emit.proofs out=Emit.proofs s /\ segment s out w z (obligation p::expr q::st) st cs rs cs rs.

Lemma sequence k xs ys s out w ps qs st cs rs :
  (forall x y s out w p q st, coherent s w -> In x xs -> In y ys ->
    at_key w x p -> at_key w y q -> Emit.convert k x y s=Some out ->
    exists z, coherent out z /\ extends w z /\ Emit.proofs out=Emit.proofs s /\
    segment s out w z (obligation p::expr q::st) st cs rs cs rs) ->
  coherent s w -> Forall2 (at_key w) xs ps -> Forall2 (at_key w) ys qs ->
  Emit.pairwise (Emit.convert k) xs ys s=Some out -> exists z before,
  congruences ps qs st=Some before /\ coherent out z /\ extends w z /\
  Emit.proofs out=Emit.proofs s /\ segment s out w z before st cs rs cs rs.
Proof.
  revert ys ps qs s w. induction xs as [|x xs IH]; intros ys ps qs s w F C X Y.
  - inversion X; subst; destruct Y; cbn [Emit.pairwise]; try discriminate.
    intros [= <-]; exists w,st; split; [reflexivity|]. split; auto; split; auto using extends_refl,idle.
  - inversion X as [|? p ? ptrs K L]; subst; destruct Y as [|y q ys qs J M]; [discriminate|].
    cbn [Emit.pairwise]. destruct (Emit.convert k x y s) as [mid|] eqn:V; [|discriminate].
    intro R. assert (Len:length xs=length ys).
    { clear -R. revert ys mid R; induction xs; intros [|y ys] mid R; cbn in R|-*; try discriminate; auto.
      destruct (Emit.convert k a y mid); try discriminate; f_equal; eauto. }
    assert (G:exists tail,congruences ptrs qs st=Some tail).
    { apply Forall2_length in L,M. assert (B:length ptrs=length qs) by lia.
      clear -B. revert qs B. induction ptrs; intros [|q qs] B; cbn in B|-*; try discriminate.
      - eexists; reflexivity.
      - destruct (IHptrs qs ltac:(lia)) as [t T]; rewrite T; eexists; reflexivity. }
    destruct G as [before B].
    destruct (F x y s mid w p q before C (or_introl eq_refl) (or_introl eq_refl) K J V)
      as [v [C' [G [P S]]]].
    destruct (IH ys ptrs qs mid v (fun x y s out w p q st C X Y=>F x y s out w p q st C
      (or_intror X) (or_intror Y)) C' ltac:(eapply grow_list; [|exact L]; eauto using key_grow)
      ltac:(eapply grow_list; [|exact M]; eauto using key_grow) R) as [z [tail [B' [C'' [G' [P' S']]]]]].
    rewrite B in B'; injection B' as <-. exists z,(obligation p::expr q::before).
    split; [cbn [congruences]; now rewrite B|]. split; auto. split; [eapply extends_trans; eauto|].
    split; [congruence|eapply compose; eauto].
Qed.

Lemma reflexive s w p st cs rs : coherent s w ->
  solved s (Emit.emit 24 0 s) w st cs rs p p.
Proof. intro C; exists w; split; [now apply Intern.emit_coherent|].
  split; [apply extends_refl|]; split; [reflexivity|]. apply single with (cmd:=(24%N,0%N));
    [reflexivity|unfold execute; cbn [load stack]; now rewrite Nat.eqb_refl]. Qed.

Lemma expanded s out w x y u p q st cs rs k :
  coherent s w -> prepared x -> prepared y -> at_key w x p -> at_key w y q -> Depth.unfold_head x=Some u ->
  (forall mid v r, coherent mid v -> prepared u -> at_key v u r -> at_key v y q ->
    Emit.convert k u y mid=Some out -> solved mid out v st cs rs r q) ->
  (match Emit.expression u s with Some next=>Emit.convert k u y (Emit.emit 27 0 next)|None=>None end)=Some out ->
  solved s out w st cs rs p q.
Proof. intros C X Y K J D IH.
  destruct (physical _ _ C _ _ K) as [id [xs [ps [v [_ [_ [_ M]]]]]]].
  destruct (Templates.unfold_ready _ _ _ D (conj X M)) as [U _].
  destruct (Intern.expression _ U s w (obligation p::expr q::st) cs rs C)
    as [mid [w1 [r [W [C1 [[G _] [L [P R]]]]]]]]; rewrite W; intro V.
  destruct (IH (Emit.emit 27 0 mid) w1 r (Intern.emit_coherent _ _ _ _ C1) U L
    (key_grow _ _ _ _ G J) V) as [z [C2 [G' [P' R']]]].
  exists z; split; auto; split; [eapply extends_trans; eauto|].
  split; [now rewrite P',<-P|]. eapply compose; [exact R|]; eapply compose; [|exact R'].
  exact (unfold_step mid w1 x u p q r st cs rs C1 X (key_grow _ _ _ _ G K) L D).
Qed.

(** Interpret the actual sequence returned by convert. The caller retains
    every item beneath the pair of live conversion operands. *)
Theorem convert : forall k x y s out w p q st cs rs,
  coherent s w -> prepared x -> prepared y -> at_key w x p -> at_key w y q ->
  Emit.convert k x y s=Some out -> solved s out w st cs rs p q.
Proof.
  induction k as [|k IH]; intros x y s out w p q st cs rs C X Y K J; cbn [Emit.convert];
  destruct (Raw.equal x y) eqn:E.
  all: try solve [intros [= <-]; apply Raw.equal_sound in E; subst y;
    rewrite (key_unique _ _ _ _ _ C K J); now apply reflexive].
  - destruct (Depth.unfold_head x) as [u|] eqn:D.
    + apply (expanded s out w x y u p q st cs rs k C X Y K J D); eauto.
    + destruct (Depth.unfold_head y) as [u|] eqn:D'.
      * intro V. destruct (expanded (Emit.emit 25 0 s) out w y x u q p st cs rs k
          (Intern.emit_coherent _ _ _ _ C) Y X J K D' ltac:(eauto) V) as [z [F [G [P R]]]].
        exists z; split; auto; split; auto; split; auto. eapply compose; [|exact R].
        apply single with (cmd:=(25%N,0%N)); reflexivity.
      * destruct x as [i|id xs],y as [j|tag ys]; try discriminate.
        destruct (N.eqb id tag) eqn:A; [apply N.eqb_eq in A; subst tag|discriminate].
        destruct (located _ _ _ _ _ C K) as [ps [v [M [L _]]]].
        destruct (located _ _ _ _ _ C J) as [qs [u [N [L' _]]]]. intro V.
        assert (children : forall id xs, prepared (Raw.node id xs) -> forall x, In x xs -> prepared x).
        { intros i args H; inversion H; subst; now apply Forall_forall. }
        destruct (sequence k xs ys (Emit.emit 26 0 s) out w ps qs st cs rs
          ltac:(intros a b s0 out0 w0 p0 q0 st0 H A B K0 J0 W; exact (IH a b s0 out0 w0 p0 q0 st0 cs rs H (children _ _ X _ A) (children _ _ Y _ B) K0 J0 W)) (Intern.emit_coherent _ _ _ _ C)
          L L' V) as [z [before [B [C' [G [P R]]]]]].
        exists z; split; auto; split; auto; split; auto. eapply compose; [|exact R].
        apply single with (cmd:=(26%N,0%N)); [reflexivity|]. unfold execute; cbn [load stack nodes].
        rewrite M; cbn [bind]; rewrite N; cbn [bind symbol Unification.children]; now rewrite N.eqb_refl,B.
Qed.
Print Assumptions convert.
