From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords Serial.
Import ListNotations.

(** The stream decoder tries admissible lengths in increasing order.
    It stores the accepted prefix backwards.  At a power of two the
    width increases by the fixed constant c.  The extra gap then has c
    bits for each word already counted.  Traversing that unary counter
    also constructs the countdown to the next change of width. *)
Inductive state := Boundary | Remaining | Grow | Extra | ReadExtra
  | Width | ReadWidth | DropN | DropR | Discard | More
  | Group | Marks | ReadGroup | DropMarks.
Definition argc s :=
  match s with Boundary|Remaining => 4 | Grow => 6
  | Extra|ReadExtra|Width|ReadWidth => 5 | DropN => 3 | DropR => 2
  | Discard => 1 | More => 0
  | Group => 2 | Marks|ReadGroup => 4 | DropMarks => 1 end.
Inductive conf := Go (s : state) (focus : tree) (regs : list tree)
  | Rejected | Pack (word_bank : NetWords.net).
Definition Framed a b := Go Group a [b;Nil].
Definition Grouped a := Pack (Meet Wrap a [Nil]).
Fixpoint marks k t := match k with 0 => t | S j => Bit false (marks j t) end.
Definition unary n := marks n Nil.
Definition spill xs := fold_right Cell Nil xs.

Definition rule (c:nat) s h : option conf :=
  let a:=Wire 0 in let b:=Wire 1 in let u:=Wire 2 in let v:=Wire 3 in
  let z:=Wire 4 in let x:=Wire 5 in let y:=Wire 6 in
  match s,h with
  (* regs: reversed bits, word count, countdown, width *)
  | Boundary,E => Some (Go DropN b [u;a;v])
  | Boundary,Digit bit => Some (Go Remaining v [Bit bit a;b;u;z])
  (* regs: stream, reversed bits, word count, width *)
  | Remaining,E => Some (Go Grow u [a;b;marks c v;unary 1;Nil;Nil])
  | Remaining,Digit false => Some (Go Width z [b;u;Bit false v;a;Nil])
  (* regs: stream, reversed bits, new width, countdown, count, extra gap *)
  | Grow,Digit false => Some (Go Grow a [b;u;v;Bit false z;Bit false x;marks c y])
  | Grow,E => Some (Go Extra x [a;b;u;Bit false z;v])
  (* regs: stream, reversed bits, width, new count, new countdown *)
  | Extra,Digit false => Some (Go ReadExtra b [a;u;v;z;x])
  | Extra,E => Some (Go Width u [a;b;v;z;Nil])
  | ReadExtra,Digit bit => Some (Go Extra b [a;Bit bit u;v;z;x])
  | ReadExtra,E => Some (Go More (spill [a;b;u;v;z]) [])
  (* regs: stream, reversed bits, new count, new countdown, used marks *)
  | Width,Digit false => Some (Go ReadWidth b [a;u;v;z;Bit false x])
  | Width,E => Some (Go Boundary a [b;u;v;z])
  | ReadWidth,Digit bit => Some (Go Width b [a;Bit bit u;v;z;x])
  | ReadWidth,E => Some (Go More (spill [a;b;u;v;z]) [])
  | DropN,Digit false => Some (Go DropN a [b;u;v])
  | DropN,E => Some (Go DropR a [b;u])
  | DropR,Digit false => Some (Go DropR a [b;u])
  | DropR,E => Some (Framed a b)
  | More,C => Some (Go Discard a [b])
  | More,E => Some Rejected
  | Discard,Digit _ => Some (Go Discard a [b])
  | Discard,E => Some (Go More a [])
  (* Group takes the backwards stream; every completed word is prepended. *)
  | Group,Digit bit => Some (Go Marks b [Bit bit a;Nil;Nil;u])
  | Group,E => Some (Go DropMarks a [b])
  | Marks,Digit false => Some (Go ReadGroup b [a;Bit false u;v;z])
  | Marks,E => Some (Go Group a [b;Cell u v])
  | ReadGroup,Digit bit => Some (Go Marks b [a;u;Bit bit v;z])
  | DropMarks,Digit false => Some (Go DropMarks a [b])
  | DropMarks,E => Some (Grouped a)
  | _,_ => None end.

Definition boundary n :=
  match n with Go _ t xs => wires t ++ flat_map wires xs
  | Rejected => [] | Pack p => NetWords.boundary p end.
Definition rhs n :=
  match n with Go _ t xs => S (agents t + fold_right Nat.add 0 (map agents xs))
  | Rejected => 1 | Pack p => rhs_size p end.
Definition right_arity n := match n with Go s _ xs => length xs = argc s | Rejected => True | Pack p => well_formed p end.
Lemma wires_marks n t : wires (marks n t) = wires t.
Proof. induction n; simpl; auto. Qed.
Lemma agents_marks n t : agents (marks n t) = n + agents t.
Proof. induction n; simpl; lia. Qed.
Lemma rules_linear c s h n : rule c s h = Some n ->
  Permutation (boundary n) (seq 0 (arity h + argc s)) /\
  rhs n <= 8+c /\ right_arity n.
Proof.
  destruct s,h; try destruct b; cbn; intros H; inversion H; subst; cbn;
  rewrite ?wires_marks, ?agents_marks; cbn;
  try (split; [apply NoDup_Permutation | split; cbn; lia]);
  try (repeat constructor; simpl; intuition congruence); simpl; intuition congruence.
Qed.
Definition plug_conf env n :=
  match n with Go s t xs => Go s (plug env t) (map (plug env) xs)
  | Rejected => Rejected | Pack p => Pack (reconnect env p) end.
Definition fire c n :=
  match n with Go s t xs =>
    match inspect t with None => None | Some (h,ch) =>
    if length xs =? argc s then option_map (plug_conf (ch ++ xs)) (rule c s h) else None end
  | Pack p => option_map Pack (NetWords.fire p) | Rejected => None end.
Inductive run c : nat -> conf -> conf -> Prop :=
| zero n : run c 0 n n
| step n p q k : fire c n = Some p -> run c k p q -> run c (S k) n q.
Lemma follow c i n p : run c i n p -> forall j q, run c j p q -> run c (i+j) n q.
Proof. induction 1; cbn; eauto using step. Qed.
Lemma plug_marks env i t : plug env (marks i t) = marks i (plug env t).
Proof. induction i; cbn; congruence. Qed.
Lemma marks_plus n m t : marks n (marks m t) = marks (n+m) t.
Proof. induction n; cbn; congruence. Qed.
Fixpoint stream bs := match bs with [] => Nil | b::tl => Bit b (stream tl) end.
Lemma prefix_ok c p : forall bs revbits n r used,
  run c (2*length p+1)
    (Go Width (unary (length p)) [stream (p++bs);stream revbits;n;r;unary used])
    (Go Boundary (stream bs) [stream (rev p++revbits);n;r;unary (length p+used)]).
Proof.
  induction p; intros.
  - cbn; eapply step; [reflexivity|constructor].
  - replace (2*length (a::p)+1) with (S (S (2*length p+1))) by (cbn;lia).
    cbn [length rev app stream]. rewrite <-app_assoc; cbn [app].
    specialize (IHp bs (a::revbits) n r (S used)).
    rewrite (Nat.add_succ_r (length p) used) in IHp.
    do 2 (eapply step; [reflexivity|]); exact IHp.
Qed.

Lemma prefix_extra c p : forall bs revbits w n r,
  run c (2*length p+1)
    (Go Extra (unary (length p)) [stream (p++bs);stream revbits;w;n;r])
    (Go Width w [stream bs;stream (rev p++revbits);n;r;Nil]).
Proof.
  induction p; intros.
  - cbn; eapply step; [reflexivity|constructor].
  - replace (2*length (a::p)+1) with (S (S (2*length p+1))) by (cbn;lia).
    cbn [length rev app stream]. rewrite <-app_assoc; cbn [app].
    do 2 (eapply step; [reflexivity|]); exact (IHp bs (a::revbits) w n r).
Qed.
Lemma grow_count c n : forall bits old width r a extra,
  run c (S n) (Go Grow (unary n) [bits;old;width;unary r;unary a;unary extra])
    (Go Extra (unary (c*n+extra)) [bits;old;width;unary (S (n+a));unary (n+r)]).
Proof.
  induction n; intros.
  - rewrite Nat.mul_0_r; eapply step; [reflexivity|constructor].
  - eapply step; [reflexivity|]. cbn [plug_conf map plug nth app]. rewrite plug_marks.
    unfold unary at 1 in IHn. specialize (IHn bits old width (S r) (S a) (c+extra)).
    rewrite Nat.mul_succ_r.
    replace (c*n+c+extra) with (c*n+(c+extra)) by lia.
    rewrite !Nat.add_succ_r in IHn. unfold unary. cbn [plug nth]. rewrite marks_plus. exact IHn.
Qed.

Definition exponent n := Nat.log2_up (n+2).
Definition width c n := c*exponent n.
Definition gapleft n := 2^exponent n - (n+2).
Lemma ex_bound n : 2^(Nat.pred (exponent n)) < n+2 <= 2^exponent n.
Proof. apply Nat.log2_up_spec; lia. Qed.
Lemma ex_step n :
  (gapleft n=0 /\ exponent (S n)=S (exponent n) /\ gapleft (S n)=S n) \/
  (gapleft n=S (gapleft (S n)) /\ exponent (S n)=exponent n).
Proof.
  pose proof (ex_bound n) as [L U]; unfold gapleft.
  destruct (Nat.eq_dec (n+2) (2^exponent n)) as [E0|E0].
  - assert (E1: exponent (S n)=S (exponent n)).
    { unfold exponent at 1. replace (S n+2) with (S (2^exponent n)) by lia.
      apply Nat.log2_up_succ_pow2; lia. }
    left; rewrite E1, Nat.pow_succ_r'; lia.
  - assert (E1: exponent (S n)=exponent n).
    { unfold exponent at 1. apply Nat.log2_up_unique; [apply Nat.log2_up_pos; lia|lia]. }
    right; rewrite E1; lia.
Qed.
Definition boundary_state c n bs reversed :=
  Go Boundary (stream bs) [stream reversed;unary n;unary (gapleft n);unary (width c n)].
Definition delta c n := bits c (S n) - bits c n.
Lemma len_step c n : bits c (S n)=bits c n + delta c n.
Proof.
  pose proof (Nat.log2_up_le_mono (n+2) (S n+2) ltac:(lia)).
  assert (bits c n <= bits c (S n)) by (unfold bits; apply Nat.mul_le_mono; [lia|apply Nat.mul_le_mono_l; assumption]).
  unfold delta; lia.
Qed.
Lemma delta_cases c n :
  (gapleft n=0 /\ width c (S n)=c+width c n /\ gapleft (S n)=S n /\
   delta c n=c*n+width c (S n)) \/
  (gapleft n=S (gapleft (S n)) /\ width c (S n)=width c n /\
   delta c n=width c n).
Proof.
  destruct (ex_step n) as [[R [E R']]|[R E]]; [left|right];
    unfold delta,bits,width; fold (exponent (S n)) (exponent n); rewrite E; nia.
Qed.
Lemma advance c n p : 0<c -> length p=delta c n -> forall bs revbits,
  exists v, run c v (boundary_state c n (p++bs) revbits)
    (boundary_state c (S n) bs (rev p++revbits)) /\ v<=8*length p.
Proof.
  intros C Len bs acc. assert (Pos: 0<width c n)
    by (unfold width,exponent; pose proof (Nat.log2_up_pos (n+2) ltac:(lia)); nia).
  destruct (delta_cases c n) as [[R [W [R' D]]]|[R [W D]]].
  - remember (firstn (c*n) p) as extra. remember (skipn (c*n) p) as std.
    assert (P:p=extra++std) by (subst; now rewrite firstn_skipn).
    assert (Le:length extra=c*n) by (subst;rewrite length_firstn;lia).
    assert (Ls:length std=width c (S n)) by (subst;rewrite length_skipn;lia).
    exists (S (S (S n+(2*length extra+1+(2*length std+1))))); split; [|nia].
    unfold boundary_state. rewrite R. destruct p as [|b tl]; [cbn [length] in Len;lia|].
    do 2 (eapply step; [reflexivity|]). cbn [plug_conf map plug nth app]; rewrite plug_marks.
    match goal with |- run _ ?steps _ ?out => change (run c steps (Go Grow (unary n)
      [stream ((b::tl)++bs);stream acc;marks c (unary (width c n));unary 1;unary 0;unary 0]) out) end.
    rewrite P,<-app_assoc.
    eapply follow; [apply grow_count|].
    rewrite !Nat.add_0_r,(Nat.add_1_r n). eapply follow.
    + rewrite <-Le. apply prefix_extra.
    + unfold unary at 1; rewrite marks_plus,<-W.
      rewrite R',rev_app_distr, <-app_assoc.
      pose proof (prefix_ok c std bs (rev extra++acc) (unary (S n)) (unary (S n)) 0) as F0.
      rewrite Nat.add_0_r,Ls in F0. rewrite Ls. exact F0.
  - exists (S (S (2*length p+1))); split; [|lia].
    unfold boundary_state; rewrite R.
    destruct p as [|b tl]; [cbn [length] in Len;lia|].
    do 2 (eapply step; [reflexivity|]). rewrite W.
    pose proof (prefix_ok c (b::tl) bs acc (unary (S n)) (unary (gapleft (S n))) 0) as F0.
    rewrite Nat.add_0_r in F0; rewrite <-D,<-Len. exact F0.
Qed.

Lemma prefix_length c n : 0<c -> forall p bs, length p=bits c n ->
  exists w, run c w (boundary_state c 0 (p++bs) []) (boundary_state c n bs (rev p)) /\
  w <= 8*length p.
Proof.
  intros C; induction n as [|n IH]; intros p bs L.
  - destruct p; [exists 0; split; [constructor|lia]|discriminate].
  - set (a:=firstn (bits c n) p). set (b:=skipn (bits c n) p).
    assert (E0:p=a++b) by (unfold a,b; now rewrite firstn_skipn).
    pose proof (len_step c n).
    assert (La:length a=bits c n) by (unfold a;rewrite length_firstn;lia).
    assert (Lb:length b=delta c n) by (unfold b;rewrite length_skipn;lia).
    destruct (IH a (b++bs) La) as [v [V B]].
    destruct (advance _ _ _ C Lb bs (rev a)) as [u [U D]].
    exists (v+u); split; [rewrite E0,<-app_assoc,rev_app_distr; eapply follow; eauto|lia].
Qed.
Lemma drop_r c r a w : run c (S r) (Go DropR (unary r) [a;w]) (Framed a w).
Proof. induction r. all: eapply step; [reflexivity|]; auto using zero. Qed.
Lemma drop_n c n r a w : run c (S n + S r) (Go DropN (unary n) [unary r;a;w]) (Framed a w).
Proof. induction n; eapply step; try reflexivity; [exact (drop_r c r a w)|exact IHn]. Qed.

Lemma exponent_pos n : 0<exponent n.
Proof. unfold exponent; apply Nat.log2_up_pos; lia. Qed.
Lemma gapleft_bound n : gapleft n <= n+2.
Proof.
  pose proof (ex_bound n); pose proof (exponent_pos n); unfold gapleft.
  destruct (exponent n); [lia|]. cbn [Nat.pred] in *. rewrite Nat.pow_succ_r'; lia.
Qed.
Theorem discover_valid c bs n : 0<c -> length bs=bits c n ->
  exists w, run c w (boundary_state c 0 bs []) (Framed (stream (rev bs)) (unary (width c n))) /\
    w <= 11*(length bs+1).
Proof.
  intros C L. destruct (prefix_length c n C bs [] L) as [v [V Cost]].
  rewrite app_nil_r in V. exists (v+S (S n+S (gapleft n))); split.
  - eapply follow; [exact V|]. eapply step; [reflexivity|apply drop_n].
  - pose proof (gapleft_bound n); pose proof (exponent_pos n).
    change (length bs=n*(c*exponent n)) in L.
    assert (n<=length bs) by (rewrite L; apply Nat.le_mul_r; nia). lia.
Qed.

Lemma take_group c w : forall bs used current acc,
  run c (2*length w+1)
    (Go Marks (unary (length w)) [stream (w++bs);unary used;stream current;acc])
    (Go Group (stream bs) [unary (length w+used);Cell (stream (rev w++current)) acc]).
Proof.
  induction w; intros.
  - cbn; eapply step; [reflexivity|constructor].
  - replace (2*length (a::w)+1) with (S (S (2*length w+1))) by (cbn;lia).
    cbn [length rev app stream]; rewrite <-app_assoc; cbn [app].
    specialize (IHw bs (S used) (a::current) acc).
    rewrite (Nat.add_succ_r (length w) used) in IHw.
    do 2 (eapply step; [reflexivity|]); exact IHw.
Qed.
Lemma drop_marks c w a : run c (S w) (Go DropMarks (unary w) [a]) (Grouped a).
Proof. induction w. all: eapply step; [reflexivity|]; auto using zero. Qed.

Lemma split_reverse c k : 0<k -> forall ws, Forall (fun w : list bool => length w=k) ws ->
  forall acc, run c (length ws*(2*k+2)+(2+k))
    (Go Group (stream (flat_map (@rev bool) ws)) [unary k;chain acc])
    (Grouped (chain (map stream (rev ws) ++ acc))).
Proof.
  intros K ws H; induction H as [|word ws L H IH]; intros acc.
  - cbn. eapply step; [reflexivity|apply drop_marks].
  - cbn [length Nat.mul flat_map rev map].
    pose proof (length_rev word) as E. destruct (rev word) as [|b tl] eqn:W;
    [cbn in E; lia|]. rewrite map_app,<-app_assoc; cbn [map app].
    match goal with |- run _ ?cost _ _ => replace cost
      with (S ((2*length (b::tl)+1)+(length ws*(2*k+2)+(2+k)))) by (cbn; cbn in E; lia) end.
    eapply step; [reflexivity|]. eapply follow.
    + match goal with |- run _ ?j _ ?z => change (run c j (Go Marks (unary k)
        [stream ((b::tl)++flat_map (@rev bool) ws);unary 0;stream [];chain acc]) z) end.
      rewrite <-L,<-E. apply take_group.
    + rewrite Nat.add_0_r,E,L,app_nil_r,<-W,rev_involutive. exact (IH (stream word::acc)).
Qed.

Lemma rev_concat (ws:list (list bool)) :
  rev (concat ws)=flat_map (@rev bool) (rev ws).
Proof.
  induction ws; cbn; auto; rewrite rev_app_distr,IHws,flat_map_app; cbn.
  now rewrite app_nil_r.
Qed.
Lemma length_uniform {A} k (xs:list (list A)) :
  Forall (fun w=>length w=k) xs -> length (concat xs)=length xs*k.
Proof. induction 1; cbn; auto; rewrite length_app; lia. Qed.
Lemma pack_run c k p q : runs k p q -> run c k (Pack p) (Pack q).
Proof. induction 1; [constructor|eapply step; [cbn; now rewrite H|exact IHruns]]. Qed.
(** Initial state is determined by c alone.  The decoder and the
    serial-word builder share a single negative control throughout. *)
Theorem serial_bit_bank c ws : 0<c ->
  Forall (fun w:list bool => length w=width c (length ws)) ws ->
  exists w t, run c w (boundary_state c 0 (concat ws) []) (Pack (Answer t)) /\
    regular (Nat.log2_up (length ws)) t /\
    words t = map stream ws ++ repeat Blank (2^(Nat.log2_up (length ws))-length ws) /\
    w <= (100+c)*(length (concat ws)+1).
Proof.
  intros C W. set (n:=length ws) in *; set (k:=width c n) in *.
  pose proof (length_uniform k ws W) as Size; fold n in Size.
  assert (Len:length (concat ws)=bits c n) by exact Size.
  assert (Pos:0<k) by (unfold k,width;pose proof (exponent_pos n); nia).
  destruct (discover_valid c (concat ws) n C Len) as [v [V Bv]].
  pose proof (split_reverse c k Pos (rev ws) (Forall_rev W) []) as U.
  rewrite rev_involutive, app_nil_r, length_rev, <-rev_concat in U; fold n in U.
  destruct (serial_word_bank (map stream ws)) as [z [t [Z [Rt [Et Bz]]]]].
  rewrite length_map in Rt,Et,Bz. fold n in Rt,Et,Bz.
  exists (v+(n*(2*k+2)+(2+k)+z)),t. split.
  - eapply follow; [exact V|].
    eapply follow; [exact U|exact (pack_run _ _ _ _ Z)].
  - split; [exact Rt|]. split; [exact Et|].
    destruct n as [|n'] eqn:N.
    + assert (k=c) by (unfold k,width,exponent; change (c*1=c); lia).
      nia.
    + assert (k<=length (concat ws)) by nia.
      assert (S n'<=length (concat ws)) by nia. nia.
Qed.

Lemma unary_stream n : unary n=stream (repeat false n).
Proof. induction n; cbn [repeat stream]; [reflexivity|cbn [unary marks]; now f_equal]. Qed.
Lemma erase_tape c p : forall todo,
  run c (S (length p)) (Go Discard (stream p) [todo]) (Go More todo []).
Proof. induction p; intros. all: eapply step; [reflexivity|]. constructor. apply IHp. Qed.
Lemma erase_tapes c ps :
  run c (S (2*length ps+length (concat ps))) (Go More (spill (map stream ps)) []) Rejected.
Proof.
  induction ps as [|p ps IH].
  - cbn; eapply step; [reflexivity|constructor].
  - cbn [length concat]; rewrite length_app.
    replace (S (2*S (length ps)+(length p+length (concat ps))))
      with (S (S (length p)+S (2*length ps+length (concat ps)))) by lia.
    eapply step; [reflexivity|]. eapply follow; [apply erase_tape|exact IH].
Qed.
Definition junk x1 x2 x3 x4 x5 := Go More (spill [x1;x2;x3;x4;x5]) [].
Lemma clean_junk c a bs b d e :
  run c (11+(a+length bs+b+d+e))
    (junk (unary a) (stream bs) (unary b) (unary d) (unary e)) Rejected.
Proof.
  rewrite !unary_stream; pose proof (erase_tapes c [repeat false a;bs;repeat false b;repeat false d;repeat false e]) as H.
  cbn [concat length] in H; rewrite !length_app,!repeat_length in H; cbn [length] in H.
  replace (11+(a+length bs+b+d+e)) with
    (S (2*5+(a+(length bs+(b+(d+(e+0))))))) by lia; exact H.
Qed.
Lemma short_width c p : forall left acc n r used, length p < left ->
  run c (2*length p+2)
    (Go Width (unary left) [stream p;stream acc;unary n;unary r;unary used])
    (junk (unary (left-S (length p))) (stream (rev p++acc)) (unary n) (unary r)
      (unary (S (length p+used)))).
Proof.
  induction p as [|bit p IH]; intros [|l] acc n r used Short; try lia.
  - cbn [length Nat.mul rev app stream Nat.sub]; rewrite Nat.sub_0_r.
    do 2 (eapply step; [reflexivity|]); constructor.
  - replace (2*length (bit::p)+2) with (S (S (2*length p+2))) by (cbn;lia).
    do 2 (eapply step; [reflexivity|]); cbn [rev length].
    rewrite <-app_assoc; cbn [app].
    specialize (IH l (bit::acc) n r (S used) ltac:(cbn in Short;lia)).
    rewrite (Nat.add_succ_r (length p) used) in IH; exact IH.
Qed.
Lemma short_extra c p : forall left acc w n r, length p < left ->
  run c (2*length p+2)
    (Go Extra (unary left) [stream p;stream acc;unary w;unary n;unary r])
    (junk (unary (left-S (length p))) (stream (rev p++acc)) (unary w) (unary n) (unary r)).
Proof.
  induction p as [|bit p IH]; intros [|l] acc w n r Short; try lia.
  - cbn [length Nat.mul rev app stream Nat.sub]; rewrite Nat.sub_0_r.
    do 2 (eapply step; [reflexivity|]); constructor.
  - replace (2*length (bit::p)+2) with (S (S (2*length p+2))) by (cbn;lia).
    do 2 (eapply step; [reflexivity|]); cbn [rev length].
    rewrite <-app_assoc; cbn [app].
    exact (IH l (bit::acc) w n r ltac:(cbn in Short;lia)).
Qed.
Lemma abort_width c p left acc n r : length p < left ->
  exists v, run c v (Go Width (unary left) [stream p;stream acc;unary n;unary r;Nil]) Rejected /\
    v <= 4*length p+length acc+left+n+r+16.
Proof.
  intros L; pose proof (short_width c p left acc n r 0 L) as R.
  eexists; split; [eapply follow; [exact R|apply clean_junk]|].
  rewrite length_app,length_rev; lia.
Qed.
Lemma abort_extra c p left acc w n r : length p < left ->
  exists v, run c v (Go Extra (unary left) [stream p;stream acc;unary w;unary n;unary r]) Rejected /\
    v <= 4*length p+length acc+left+w+n+r+16.
Proof.
  intros L; pose proof (short_extra c p left acc w n r L) as R.
  eexists; split; [eapply follow; [exact R|apply clean_junk]|].
  rewrite length_app,length_rev; lia.
Qed.

Lemma prefix_cost_bounds c n : 0<c -> n <= bits c n /\ c*n <= bits c n /\
  width c n <= bits c n+c /\ width c (S n) <= bits c n+2*c.
Proof.
  intros C; pose proof (exponent_pos n).
  assert (W:width c n<=bits c n+c).
  { destruct n; [change (c*1<=0+c);lia|].
    change (c*exponent (S n)<=S n*(c*exponent (S n))+c); nia. }
  split; [change (n<=n*(c*exponent n));apply Nat.le_mul_r;nia|].
  split; [change (c*n<=n*(c*exponent n));nia|].
  split; [exact W|]. destruct (delta_cases c n) as [[_ [Eq _]]|[_ [Eq _]]]; lia.
Qed.
Lemma abort_gap c n p acc : 0<c -> 0<length p<delta c n ->
  exists v, run c v (boundary_state c n p acc) Rejected /\
    v<=8*length p+length acc+8*bits c n+4*c+40.
Proof.
  intros C Len. destruct p as [|b tl]; [cbn [length] in Len;lia|].
  pose proof (prefix_cost_bounds c n C) as [N [C0 [W0 W1]]].
  pose proof (gapleft_bound (S n)) as G.
  destruct (delta_cases c n) as [[R [W [R' D]]]|[R [W D]]].
  - assert (GrowRun :
      run c (2+S n) (boundary_state c n (b::tl) acc)
       (Go Extra (unary (c*n)) [stream (b::tl);stream acc;unary (width c (S n));unary (S n);unary (S n)])).
    { unfold boundary_state; rewrite R.
      do 2 (eapply step; [reflexivity|]). cbn [plug_conf map plug nth app]; rewrite plug_marks.
      pose proof (grow_count c n (stream (b::tl)) (stream acc)
        (marks c (unary (width c n))) 1 0 0) as H.
      rewrite !Nat.add_0_r,(Nat.add_1_r n) in H.
      assert (Ew: marks c (unary (width c n))=unary (width c (S n)))
        by (unfold unary;rewrite marks_plus,W; reflexivity).
      rewrite <-Ew; exact H. }
    destruct (Nat.lt_ge_cases (length (b::tl)) (c*n)) as [Short|Long].
    + destruct (abort_extra c (b::tl) (c*n) acc (width c (S n)) (S n) (S n) Short)
        as [v [V Bv]]. eexists; split; [eapply follow; eauto|lia].
    + set (a:=firstn (c*n) (b::tl)); set (p:=skipn (c*n) (b::tl)).
      assert (E0:b::tl=a++p) by (unfold a,p;now rewrite firstn_skipn).
      assert (La:length a=c*n) by (unfold a;rewrite length_firstn;lia).
      assert (Lp:length p=length (b::tl)-c*n) by (unfold p;rewrite length_skipn;lia).
      pose proof (prefix_extra c a p acc (unary (width c (S n))) (unary (S n)) (unary (S n))) as A.
      rewrite <-E0,La in A. destruct (abort_width c p (width c (S n)) (rev a++acc)
        (S n) (S n) ltac:(lia)) as [v [V Bv]]. rewrite length_app,length_rev in Bv.
      eexists; split; [eapply follow; [exact GrowRun|eapply follow; eauto]|lia].
  - destruct (abort_width c (b::tl) (width c n) acc (S n) (gapleft (S n)) ltac:(lia))
      as [v [V Bv]]. exists (S (S v)); split; [|lia].
    unfold boundary_state; rewrite R. do 2 (eapply step; [reflexivity|]); exact V.
Qed.

Lemma bracket c b : 0<c -> exists n, bits c n<=b<bits c (S n).
Proof.
  intros C. induction b as [|b [n [L R]]].
  - exists 0; change (0<=0<1*(c*2)); lia.
  - destruct (Nat.eq_dec (S b) (bits c (S n))) as [E0|E0]; [exists (S n)|exists n;lia].
    pose proof (len_step c (S n)). pose proof (exponent_pos (S n)).
    destruct (delta_cases c (S n)) as [[_ [W [_ D]]]|[_ [_ D]]];
      unfold width in *; nia.
Qed.
Theorem serial_bit_reject c bs : 0<c -> (forall n, length bs<>bits c n) ->
  exists w, run c w (boundary_state c 0 bs []) Rejected /\ w<=(30+4*c)*(length bs+2).
Proof.
  intros C Invalid; destruct (bracket c (length bs) C) as [n [L U]].
  set (a:=firstn (bits c n) bs); set (p:=skipn (bits c n) bs).
  assert (E0:bs=a++p) by (unfold a,p;now rewrite firstn_skipn).
  assert (La:length a=bits c n) by (unfold a;rewrite length_firstn;lia).
  assert (Lp:length p=length bs-bits c n) by (unfold p;rewrite length_skipn;lia).
  destruct (prefix_length c n C a p La) as [v [V Bv]].
  rewrite <-E0 in V. specialize (Invalid n); pose proof (len_step c n).
  destruct (abort_gap c n p (rev a) C ltac:(lia)) as [w [W Bw]]. rewrite length_rev in Bw.
  exists (v+w); split; [eapply follow; eauto|nia].
Qed.
