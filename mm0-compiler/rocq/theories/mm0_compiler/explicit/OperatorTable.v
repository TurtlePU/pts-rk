From Stdlib Require Import List PeanoNat Compare_dec Bool NArith Lia.
From PTSrk.MM0Compiler.Explicit Require Scoped Conversion ScopeMasks MacroInstance.
Import ListNotations.
Import MacroInstance.

(** Declarations refer only to earlier heads. In the mathematical
    interpretation each head has a finite template in primitive vocabulary.
    A mask is indexed by bound positions, independently of formal slots. *)
Record signature:=Sig { inputs:list N; returns:N; atoms:nat }.
Definition selected mask n:=filter (ScopeMasks.bit mask) (seq 0 n).
Definition dependencies s k:=selected (nth k (inputs s) 0%N) (atoms s).
Definition result s:=selected (returns s) (atoms s).
Lemma member i m n : In i (selected m n) <-> i<n /\ ScopeMasks.bit m i=true.
Proof. unfold selected;rewrite filter_In,in_seq;intuition lia. Qed.
Record operator:=Op { spec:signature; body:Scoped.expr }.
Definition sound op:=forall i,Conversion.free (dependencies (spec op)) (body op) i -> In i (result (spec op)).
Lemma enclosed op : sound op->sealed (atoms (spec op)) (body op).
Proof. intros H i I;apply Conversion.free_atom with (ds:=dependencies (spec op)) in I.
 exact (proj1 (proj1 (member _ _ _) (H _ I))). Qed.

(** Primitive operands are either retained atoms or ordinary holes wrapped in
    the lambda telescope selected by their dependencies. *)
Inductive argument:=bound_arg (ordinal:nat) | regular_arg (slot:nat).
Definition primitive_arg s sorts x:=match x with bound_arg i=>
 if ScopeMasks.bit (returns s) i then [Scoped.atom i] else [] |regular_arg k=>
 [Scoped.telescope (map (fun i=>(sorts i,i)) (dependencies s k)) (Scoped.formal k)] end.
Lemma close_free ds ks t a : Conversion.free ds (Scoped.telescope ks t) a ->
 Conversion.free ds t a /\ ~In a (map snd ks).
Proof. induction ks as [|[z i] rest IH];cbn;[intuition|].
 intros [D F];destruct (IH F);intuition congruence. Qed.
Lemma free_apps ds xs t a : Conversion.free ds (fold_left Scoped.ap xs t) a ->
 Conversion.free ds t a \/ exists u,In u xs /\ Conversion.free ds u a.
Proof. revert t;induction xs as [|u xs IH];cbn;intros;auto.
 destruct (IH _ H) as [[F|F]|[v [I F]]];[auto|right;exists u;auto|right;exists v;auto]. Qed.
Definition primitive s sorts h xs:=Op s
 (fold_left Scoped.ap (flat_map (primitive_arg s sorts) xs) (Scoped.symbol h)).
Lemma primitive_sound s sorts h xs :
 Forall (fun x=>match x with bound_arg i=>i<atoms s|_=>True end) xs->
 sound (primitive s sorts h xs).
Proof. intros B i F;apply free_apps in F as [F|[e [I F]]];[contradiction|].
 apply in_flat_map in I as [x [I T]];apply (proj1 (Forall_forall _ _) B) in I.
 destruct x as [j|k];cbn [primitive_arg] in T.
 - destruct (ScopeMasks.bit (returns s) j) eqn:R;[|contradiction].
   destruct T as [<-|[]];cbn [Conversion.free] in F;subst;apply member;auto.
 - destruct T as [<-|[]];apply close_free in F as [F N].
   cbn [Conversion.free primitive spec] in F;rewrite map_map in N.
   change (~In i (map (fun j:nat=>j) (dependencies s k))) in N;rewrite map_id in N;contradiction. Qed.

Definition union:=fold_right N.lor 0%N.
Lemma in_union xs i : ScopeMasks.bit (union xs) i=true <->exists x,In x xs /\ ScopeMasks.bit x i=true.
Proof. induction xs as [|x xs IH];cbn [union fold_right];[change (false=true <->exists x,In x [] /\ ScopeMasks.bit x i=true);split;[discriminate|intros [? [[] _]]]|].
 rewrite ScopeMasks.member_union,orb_true_iff,IH;split;[intros [H|[v [V H]]];[exists x|exists v];cbn;auto|].
 intros [v [[<-|V] H]];[now left|right;exists v;auto]. Qed.
Definition image_mask mask names:=ScopeMasks.members (map (fun j=>nth j names 0) (selected mask (length names))).
Lemma members_at xs i : ScopeMasks.bit (ScopeMasks.members xs) i=true <-> In i xs.
Proof. induction xs as [|x xs IH];[change (false=true <->False);intuition discriminate|].
 unfold ScopeMasks.bit at 1;cbn [ScopeMasks.members fold_right];destruct (Nat.eq_dec x i) as [->|D].
 - rewrite N.setbit_eq;split;[intros;now left|reflexivity].
 - rewrite N.setbit_neq by lia;change (ScopeMasks.bit (ScopeMasks.members xs) i=true <->x=i \/ In i xs).
   rewrite IH;intuition. Qed.
Definition difference a b:=N.ldiff a b.
Lemma difference_at a b i : ScopeMasks.bit (difference a b) i=true <->
 ScopeMasks.bit a i=true /\ ScopeMasks.bit b i=false.
Proof. unfold ScopeMasks.bit,difference;rewrite N.ldiff_spec,andb_true_iff,negb_true_iff;reflexivity. Qed.
Definition application_mask s names fv :=
 N.lor (image_mask (returns s) names)
 (union (map (fun k=>difference (nth k fv 0%N) (image_mask (nth k (inputs s) 0%N) names))
             (seq 0 (length fv)))).
Definition covers ds t mask := forall i,Conversion.free ds t i->ScopeMasks.bit mask i=true.
Lemma image_exact mask names base i a : In i (selected mask (length names))->rename names base i=a ->
 ScopeMasks.bit (image_mask mask names) a=true.
Proof. intros I E;unfold image_mask;apply members_at,in_map_iff;exists i;split;auto.
 rewrite public_name in E by exact (proj1 (proj1 (member _ _ _) I));assumption. Qed.
Theorem application_support ds op names xs fv base :
 sound op -> length names=atoms (spec op) -> length xs=length fv ->
 (forall k,covers ds (fallback xs k) (nth k fv 0%N)) ->
 covers ds (opens (body op) names base xs) (application_mask (spec op) names fv).
Proof. intros S L E V i F;apply (Conversion.substitution_support (dependencies (spec op))) in F.
 unfold application_mask;rewrite ScopeMasks.member_union;apply orb_true_iff.
 destruct F as [[j [J A]]|[k [K D]]].
 - left;apply S in J;apply (image_exact _ _ base j i);[now rewrite L|exact A].
 - assert (B:k<length fv).
   { destruct (lt_dec k (length fv));auto;unfold fallback in K;rewrite nth_overflow in K by lia;contradiction. }
   right;apply in_union; eexists;split;[apply in_map,in_seq;split;[apply Nat.le_0_l|exact B]|].
   apply difference_at;split;[now apply V|].
   destruct (ScopeMasks.bit (image_mask (nth k (inputs (spec op)) 0%N) names) i) eqn:M;auto.
   exfalso;apply D;apply members_at,in_map_iff in M as [j [A J]].
   apply in_map_iff;exists j;split.
   + rewrite public_name by exact (proj1 (proj1 (member _ _ _) J));exact A.
   + unfold dependencies;now rewrite <-L. Qed.
(** The JS decoder checks body.fv & ~result = 0 before registering a
    definition. This test transfers the bit-vector invariant to its template. *)
Lemma below m n i : (m < 2 ^ N.of_nat n)%N -> ScopeMasks.bit m i=true -> i<n.
Proof. intros B E;destruct (lt_dec i n);auto;unfold ScopeMasks.bit in E.
 destruct m as [|p];[rewrite N.bits_0 in E;discriminate|].
 assert (P:(0<N.pos p)%N) by lia.
 apply (proj1 (N.log2_lt_pow2 _ _ P)) in B.
 rewrite N.bits_above_log2 in E by lia;discriminate. Qed.
Theorem definition_sound s t fv :
 covers (dependencies s) t fv -> ScopeMasks.covered fv (returns s) ->
 (returns s < 2 ^ N.of_nat (atoms s))%N -> sound (Op s t).
Proof. intros C R B i I;apply member;pose proof (R _ (C i I)) as J;
 split;[eapply below;eassumption|exact J]. Qed.
Print Assumptions primitive_sound.
Print Assumptions application_support.
Print Assumptions definition_sound.

(** Postorder code from the prefix unifier. A constructor carries the
    operand IDs and the raw keys of its bound operands in declaration order. *)
Inductive raw:=param (k:nat)|atom (i:nat)|head (op:nat) (names operands:list nat).
Record item:=Item { expression:Scoped.expr; mask:N }.
Definition zero:=Item (Scoped.symbol 0) 0%N.
Definition store:=nat->item.
Definition correct ds (v:store):=forall i,covers ds (expression(v i)) (mask(v i)).
Definition assign (v:store) i t j:=if i=?j then t else v j.
Lemma updated ds v i t : correct ds v->covers ds (expression t) (mask t)->correct ds (assign v i t).
Proof. intros V T j;unfold assign;destruct Nat.eqb;auto. Qed.
Definition operators:=list operator.
Definition get (ops:operators) h:=nth_error (rev ops) h.
Definition dictionary:=Forall sound.
Lemma earlier ops h op : dictionary ops -> get ops h=Some op -> sound op.
Proof. unfold get;intros D E;apply nth_error_In in E;apply in_rev in E.
 apply (proj1 (Forall_forall _ _) D);exact E. Qed.
Definition lower ops s floor v x : option (instruction*item):=match x with
| param k=>let m:=nth k (inputs s) 0%N in Some(hole k,Item (Scoped.formal k) m)
| atom i=>Some(name_at i,Item (Scoped.atom i) (ScopeMasks.singleton i))
| head h ks ids=>match get ops h with None=>None|Some op=>
  if (length ks=?atoms (spec op)) && (length ids=?length (inputs (spec op))) then let xs:=map (fun i=>expression(v i)) ids in
  let fv:=map (fun i=>mask(v i)) ids in
  Some(invoke (body op) ks ids,
       Item (opens (body op) ks (max floor (pool (dependencies s) ks xs)) xs)
            (application_mask (spec op) ks fv)) else None end end.
Lemma mapped_fields ds v ids k : correct ds v ->
 covers ds (fallback (map (fun i=>expression(v i)) ids) k) (nth k (map (fun i=>mask(v i)) ids) 0%N).
Proof. intro V;unfold fallback;destruct (nth_error ids k) as [i|] eqn:K.
 - pose proof (f_equal (option_map (fun i=>expression(v i))) K) as E;
   pose proof (f_equal (option_map (fun i=>mask(v i))) K) as M.
   rewrite <-nth_error_map in E,M;cbn in E,M;rewrite (nth_error_nth _ _ _ E),(nth_error_nth _ _ _ M);apply V.
 - apply nth_error_None in K;rewrite !nth_overflow by (rewrite length_map;lia);intros i []. Qed.
Lemma lowered ops s floor v x ins t : dictionary ops->correct (dependencies s) v->
 lower ops s floor v x=Some(ins,t)->covers (dependencies s) (expression t) (mask t).
Proof. intros D V;destruct x as [k|a|h ks ids];cbn [lower].
 - intros [= <- <-] i I;cbn [expression mask Conversion.free] in *;exact (proj2 (proj1 (member _ _ _) I)).
 - intros [= <- <-] i I;cbn [expression mask Conversion.free] in *;subst;now rewrite ScopeMasks.member_single,Nat.eqb_refl.
 - destruct (get ops h) as [op|] eqn:O;[|discriminate];destruct (_ && _) eqn:P;[|discriminate];apply andb_true_iff in P as [P _];apply Nat.eqb_eq in P.
   intros [= <- <-];apply application_support;auto;[eapply earlier;eassumption|now rewrite !length_map|intros;now apply mapped_fields]. Qed.
Definition keys_ok n x:=match x with param _=>True |atom i=>i<n|head _ ks _=>Forall (fun i=>i<n) ks end.
Lemma roles ops s floor v x ins t n : dictionary ops->keys_ok n x->lower ops s floor v x=Some(ins,t)->legal n ins.
Proof. intros D K;destruct x as [k|i|h ks ids];cbn [lower];try(intros [= <- <-];exact K).
 destruct (get ops h) as [op|] eqn:E;try discriminate;destruct (_ && _) eqn:B;try discriminate;apply andb_true_iff in B as [L _];apply Nat.eqb_eq in L.
 intros [= <- <-];split;[rewrite L;apply enclosed;(eapply earlier;eassumption)|exact K]. Qed.
Definition earlier_inputs s floor i x:=match x with param k=>k<?length (inputs s) |atom a=>a<?floor
 |head _ _ ids=>forallb (fun k=>k<?i) ids end.
Fixpoint build ops s floor code (i:nat) (v:store) : option (list instruction*store) :=
 match code with []=>Some([],v) |x::rest=>if earlier_inputs s floor i x then match lower ops s floor v x with None=>None|Some(ins,t)=>
 match build ops s floor rest (S i) (assign v i t) with Some(p,out)=>Some(ins::p,out)|None=>None end end else None end.
Theorem built ops s floor code n : forall i v p out,dictionary ops->correct (dependencies s) v->
 Forall (keys_ok n) code->build ops s floor code i v=Some(p,out)->Forall (legal n) p /\ correct (dependencies s) out.
Proof. induction code as [|x code IH];intros i v p out D V K;cbn [build].
 - intros [= <- <-];auto.
 - inversion K as [|? ? X C];subst;destruct (earlier_inputs s floor i x);try discriminate;destruct (lower ops s floor v x) as [[ins t]|] eqn:L;try discriminate.
   destruct (build ops s floor code (S i) (assign v i t)) as [[q u]|] eqn:B;try discriminate.
   intros [= <- <-];destruct (IH _ _ _ _ D (updated _ _ _ _ V (lowered _ _ _ _ _ _ _ D V L)) C B) as [A R].
   split;[constructor;[eapply roles;eassumption|exact A]|exact R]. Qed.
Definition empty_store:store:=fun _=>zero.
Lemma empty_correct ds : correct ds empty_store.
Proof. intros k a []. Qed.
Definition define ops s max_names program root : option operator:=
 match build ops s max_names program 0 empty_store with Some(_,out)=>
 let t:=out root in if (root<?length program) && (N.ldiff (mask t) (returns s)=?0)%N && (returns s <?2^N.of_nat(atoms s))%N
 then Some(Op s (expression t)) else None |None=>None end.
Lemma subset_bits a b : (N.ldiff a b=?0)%N=true ->ScopeMasks.covered a b.
Proof. intros D i A;apply N.eqb_eq in D;destruct (ScopeMasks.bit b i) eqn:B;auto.
 assert (ScopeMasks.bit (difference a b) i=true) by (apply difference_at;auto).
 unfold difference in H;rewrite D in H;discriminate. Qed.
Theorem defined ops s n code root op : dictionary ops->Forall (keys_ok n) code->
 define ops s n code root=Some op->sound op.
Proof. unfold define;intros D K;destruct (build ops s n code 0 empty_store) as [[p out]|] eqn:B;try discriminate.
 destruct (_ && _) eqn:T;try discriminate;intros [= <-];repeat rewrite andb_true_iff in T;destruct T as [[_ M] R].
 eapply definition_sound;[exact (proj2 (built _ _ _ _ _ _ _ _ _ D (empty_correct _) K B) root)|now apply subset_bits|now apply N.ltb_lt]. Qed.
Inductive declaration:=primitive_head (s:signature) (sorts:nat->nat) (symbol:nat) (args:list argument)
 | defined_head (s:signature) (max_names:nat) (program:list raw) (root:nat).
Definition all_keys n x:=match x with param _=>true|atom i=>i<?n|head _ ks _=>forallb (fun i=>i<?n) ks end.
Lemma all_known n x : all_keys n x=true->keys_ok n x.
Proof. destruct x;cbn [all_keys keys_ok];[auto|now apply Nat.ltb_lt|].
 rewrite forallb_forall,Forall_forall;intros;apply Nat.ltb_lt;auto. Qed.
Definition install ops d:=match d with
 | primitive_head s sorts h args=>if forallb (fun x=>match x with bound_arg i=>i<?atoms s|_=>true end) args
   then Some (primitive s sorts h args::ops) else None
 | defined_head s n code root=>if forallb (all_keys n) code then option_map (fun op=>op::ops) (define ops s n code root) else None end.
Theorem installed ops d more : dictionary ops->install ops d=Some more->dictionary more.
Proof. intro D;destruct d as [s sorts h args|s n p r];cbn [install];destruct (forallb _ _) eqn:K;try discriminate.
 - intros [= <-];constructor;auto;apply primitive_sound,Forall_forall;intros x I.
   apply (proj1 (forallb_forall _ _) K) in I;destruct x;auto;now apply Nat.ltb_lt.
 - destruct (define ops s n p r) as [op|] eqn:E;[|discriminate];intros [= <-];constructor;auto.
   eapply defined;[exact D| |exact E];apply Forall_forall;intros x I;apply all_known,(proj1 (forallb_forall _ _) K),I. Qed.
Fixpoint prefix ops ds:=match ds with []=>Some ops|d::rest=>match install ops d with
 | Some more=>prefix more rest|None=>None end end.
Theorem prefix_sound ds : forall ops result,dictionary ops->prefix ops ds=Some result->dictionary result.
Proof. induction ds;intros ops result D;cbn [prefix];[intros [= <-];exact D|].
 destruct (install ops a) as [more|] eqn:E;try discriminate;apply IHds;now apply (installed ops a). Qed.
Print Assumptions built.
Print Assumptions prefix_sound.

(** The store used to install a definition and the later symbolic evaluation
    of its very same postorder compute literally the same template. *)
Definition corresponds v a:=forall j,expression (v j)=values a j.
Lemma assign_save v a i t e high : count a=i -> corresponds v a ->expression t=e->
 corresponds (assign v i t) (save a e high).
Proof. intros <- C <- j;cbn [values save];unfold assign;rewrite Nat.eqb_sym;destruct Nat.eqb;auto. Qed.
Lemma read_lower ops s floor v a i x ins t : count a=i->corresponds v a->
 lower ops s floor v x=Some(ins,t)->
 let b:=evaluate (dependencies s) floor (fun j=>j) Scoped.formal a ins in
 count b=S i /\ corresponds (assign v i t) b.
Proof. intros C E;destruct x as [k|j|h ks ids];cbn [lower].
 - intros [= <- <-];split;[cbn;congruence|apply assign_save;auto].
 - intros [= <- <-];split;[cbn;congruence|apply assign_save;auto].
 - destruct (get ops h);try discriminate;destruct (_ && _);try discriminate.
   intros [= <- <-];split;[cbn;congruence|];cbn [evaluate];rewrite map_id;apply assign_save;auto;cbn [expression].
   rewrite (map_ext (fun j=>expression (v j)) (values a) E ids);reflexivity. Qed.
Theorem definition_readback ops s floor xs : forall i v a code out,
 count a=i->corresponds v a->build ops s floor xs i v=Some(code,out)->
 corresponds out (scan (dependencies s) floor (fun j=>j) Scoped.formal code a).
Proof. induction xs as [|x xs IH];intros i v a code out C E;cbn [build].
 - intros [= <- <-];exact E.
 - destruct (earlier_inputs _ _ _ _);try discriminate;destruct (lower _ _ _ _ _) as [[ins t]|] eqn:N;try discriminate.
   destruct (build _ _ _ _ _ _) as [[q end_]|] eqn:B;try discriminate;intros [= <- <-].
   destruct (read_lower _ _ _ _ _ _ _ _ _ C E N) as [J V];apply (IH _ _ _ _ _ J V B). Qed.
Print Assumptions definition_readback.
