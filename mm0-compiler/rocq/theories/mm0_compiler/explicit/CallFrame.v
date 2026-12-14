From Stdlib Require Import List PeanoNat Compare_dec Bool NArith Lia.
From PTSrk.MM0Compiler.Explicit Require SchemaRead ScopeMasks OperatorTable MacroInstance ReleaseMeaning.
Import ListNotations.

(** Occurrence in MM0 includes binder names. Opening a definition introduces
    additional names, but all such keys lie above the real-atom interval. *)
Lemma occurrence ds ren arg body i : In i (Scoped.uses ds (Scoped.instance ren arg body)) ->
 (exists j,ren j=i) \/ exists k,In i (Scoped.uses ds (arg k)).
Proof. induction body;cbn;intros I.
 - destruct I as [<-|[]];left;eauto.
 - right;eauto.
 - contradiction.
 - apply in_app_or in I;intuition.
 - destruct I as [<-|I];[left;eauto|auto]. Qed.
Definition tracks ds floor e mask:=forall i,i<floor->In i (Scoped.uses ds e)->ScopeMasks.bit mask i=true.
Lemma atom_tracks ds floor a : tracks ds floor (Scoped.atom a) (ScopeMasks.singleton a).
Proof. intros i _ [<-|[]];rewrite ScopeMasks.member_single;apply Nat.eqb_refl. Qed.
Lemma formal_tracks ds floor k mask : (forall i,In i (ds k)->ScopeMasks.bit mask i=true)->
 tracks ds floor (Scoped.formal k) mask.
Proof. intros H i _;apply H. Qed.
Theorem application_tracks ds floor body names xs masks base :
 floor<=base -> length xs=length masks ->
 (forall a,In a names->ScopeMasks.bit (OperatorTable.union masks) a=true) ->
 (forall k,tracks ds floor (MacroInstance.fallback xs k) (nth k masks 0%N)) ->
 tracks ds floor (MacroInstance.opens body names base xs) (OperatorTable.union masks).
Proof. intros B L A V i I U;apply occurrence in U as [[j R]|[k K]].
 - destruct (lt_dec j (length names)) as [J|J].
   + rewrite MacroInstance.public_name in R by exact J;subst;apply A,nth_In,J.
   + rewrite MacroInstance.private_name in R by lia;lia.
 - destruct (lt_dec k (length masks)) as [J|J].
   + apply OperatorTable.in_union;exists (nth k masks 0%N);split;[apply nth_In,J|apply V;auto].
   + unfold MacroInstance.fallback in K;rewrite nth_overflow in K by lia;contradiction. Qed.

(** The argument list is the direct product of a formal descriptor and
    the information Scope stored for its actual. Bound entries carry
    a bit ordinal, ordinary entries their actual syntax and occurrence mask. *)
Inductive slot:=bound (sort id name:nat) | regular (sort id:nat) (allowed seen:N) (term:Scoped.expr).
Definition id x:=match x with bound _ i _|regular _ i _ _ _=>i end.
Definition arg x:=match x with bound _ _ _=>Scoped.symbol 0 | regular _ _ _ _ t=>t end.
Definition step x:=match x with bound _ _ a=>ScopeMasks.atom a |
 regular _ _ d v _=>ScopeMasks.regular d v end.
Fixpoint atoms xs:=match xs with []=>[]|bound _ _ a::rest=>a::atoms rest|_::rest=>atoms rest end.
Fixpoint params n xs:=match xs with []=>[]|bound z _ _::rest=>
 ReleaseMeaning.Param z (Some n) [n]::params (S n) rest
 |regular z _ d _ _::rest=>ReleaseMeaning.Param z None (OperatorTable.selected d 55)::params n rest end.
Definition values xs:=MacroInstance.fallback (map arg xs).
Definition ordinary x:=match x with regular _ _ d v _=>[(d,v)]|_=>[] end.
Lemma images_add s xs y : ScopeMasks.check s (map step xs)=Some y->
 ScopeMasks.images y=rev(combine (seq (ScopeMasks.next s) (length (atoms xs))) (atoms xs))++ScopeMasks.images s /\
 ScopeMasks.actuals y=rev(flat_map ordinary xs)++ScopeMasks.actuals s.
Proof. revert s;induction xs as [|[z i a|z i m v e] xs IH];intros s;cbn [map step ScopeMasks.check];
 [intros [= <-];split;reflexivity|..].
 - cbn [ScopeMasks.advance];destruct (ScopeMasks.bit _ _) eqn:E;try discriminate;intro H.
   destruct (IH _ H) as [A B];cbn [atoms ordinary ScopeMasks.images ScopeMasks.actuals ScopeMasks.next] in *.
   rewrite A,B;cbn [length seq combine rev flat_map List.app];rewrite <-app_assoc;auto.
 - cbn [ScopeMasks.advance];destruct (forallb _ _) eqn:E;try discriminate;intro H.
   destruct (IH _ H) as [A B];cbn [atoms ordinary ScopeMasks.images ScopeMasks.actuals ScopeMasks.next] in *.
   rewrite A,B;cbn [flat_map ordinary List.app rev];rewrite <-app_assoc;auto. Qed.
Lemma numbered start xs j : j<length xs->In (start+j,nth j xs 0) (combine (seq start (length xs)) xs).
Proof. revert start j;induction xs as [|x xs IH];intros start [|j] H;cbn in *;try lia.
 - left;now rewrite Nat.add_0_r.
 - right;replace (start+S j) with (S start+j) by lia;apply IH;lia. Qed.
Lemma projected (xs:list nat) n : map snd (combine (seq n (length xs)) xs)=xs.
Proof. revert n;induction xs;intro n;cbn;congruence. Qed.
Theorem disjoint_mask xs t : ScopeMasks.check ScopeMasks.empty (map step xs)=Some t->
 NoDup (atoms xs) /\ forall j z i d v e, j<length (atoms xs)->
 In (regular z i d v e) xs->ScopeMasks.bit v (nth j (atoms xs) 0)=true->ScopeMasks.bit d j=true.
Proof. intro C;destruct (ScopeMasks.call_fresh _ _ C) as [D F];destruct (images_add _ _ _ C) as [A B].
 cbn [ScopeMasks.images ScopeMasks.actuals ScopeMasks.next] in A,B;rewrite !app_nil_r in A,B.
 rewrite A,map_rev,projected in D;split;[apply NoDup_rev in D;now rewrite rev_involutive in D|].
 intros j z i m v e J K V;apply (F j (nth j (atoms xs) 0) m v);auto.
 - rewrite A,<-in_rev;pose proof (numbered 0 _ j J) as E;exact E.
 - rewrite B,<-in_rev;apply in_flat_map;exists (regular z i m v e);split;[exact K|now left]. Qed.

Local Opaque OperatorTable.selected.
Definition placed c x:=match x with bound z i a=>
 ReleaseMeaning.arena c i=ReleaseMeaning.Formula z (Scoped.atom a) /\ a<55
 | regular z i _ v e=>ReleaseMeaning.arena c i=ReleaseMeaning.Formula z e /\
 tracks (ReleaseMeaning.deps c) 55 e v end.
Definition footprint c:=flat_map (fun j=>Scoped.uses (ReleaseMeaning.deps c)
 (ReleaseMeaning.syntax (ReleaseMeaning.arena c j))) (ReleaseMeaning.conclusion c::ReleaseMeaning.hypotheses c).
Definition limit c:=S(max 55 (MacroInstance.maximum (footprint c))).
Definition instance d xs base:=ReleaseMeaning.Inst (MacroInstance.rename (atoms xs) base) (values xs) (seq 0 (limit d)).
Definition threshold c xs:=max 55 (MacroInstance.pool (ReleaseMeaning.deps c) (atoms xs) (map arg xs)).
Lemma contained d xs base j : In j (ReleaseMeaning.conclusion d::ReleaseMeaning.hypotheses d)->
 ReleaseMeaning.within d (instance d xs base) (ReleaseMeaning.arena d j).
Proof. intros J a A;apply in_seq;unfold limit;cbn [Nat.add];split;[lia|].
 assert (In a (footprint d)) by (apply in_flat_map;exists j;auto).
 pose proof (MacroInstance.member_bound _ _ H);lia. Qed.
Lemma value_at xs k x : nth_error xs k=Some x->values xs k=arg x.
Proof. intro I;unfold values,MacroInstance.fallback;apply nth_error_nth;rewrite nth_error_map,I;reflexivity. Qed.
Lemma descriptor_at n xs k x : nth_error xs k=Some x->
 exists j,nth_error (params n xs) k=Some (match x with
 | bound z _ a=>ReleaseMeaning.Param z (Some j) [j]
 | regular z _ d _ _=>ReleaseMeaning.Param z None (OperatorTable.selected d 55) end) /\
 (match x with bound _ _ a=>exists t,t<length (atoms xs) /\ j=n+t /\ nth t (atoms xs) 0=a | _=>True end).
Proof. revert n k;induction xs as [|[z i a|z i m v e] xs IH];intros n [|k];cbn [nth_error params atoms];try discriminate;intro E.
 - inversion E;subst;exists n;split;auto;exists 0;cbn;auto with arith.
 - destruct (IH (S n) k E) as [j [P B]];exists j;split;auto;destruct x;auto.
   destruct B as [t [L [J V]]];exists (S t);cbn;split;[lia|split;[lia|exact V]].
 - inversion E;subst;exists 0;auto.
 - exact (IH n k E). Qed.
Lemma size_params n xs : length (params n xs)=length xs.
Proof. revert n;induction xs as [|[] xs IH];cbn;auto. Qed.
Lemma all_atoms c xs : Forall (placed c) xs->forall a,In a (atoms xs)->a<55.
Proof. induction 1;intros a I;[contradiction|destruct x as [z i b|z i m v e];cbn [atoms] in I].
 - destruct I as [<-|I];[apply (proj2 H)|auto].
 - auto. Qed.
Lemma params_scope n xs : n+length (atoms xs)<=55->
 forall k a, In a (ReleaseMeaning.dependencies
 (nth k (params n xs) (ReleaseMeaning.Param 0 None [])))->a<55.
Proof. revert n;induction xs as [|[z i b|z i m v e] xs IH];intros n B [|k] a I;
 cbn [params nth ReleaseMeaning.dependencies length atoms] in *;try contradiction;auto.
 - destruct I as [<-|[]];lia.
 - eapply IH;[|exact I];lia.
 - exact (proj1 (proj1 (OperatorTable.member _ _ _) I)).
 - eapply IH;[|exact I];lia. Qed.
Theorem call_frame c d xs base t :
 ReleaseMeaning.parameters d=params 0 xs -> length (atoms xs)<=55 ->
 Forall (placed c) xs -> ScopeMasks.check ScopeMasks.empty (map step xs)=Some t ->
 threshold c xs<=base ->
 ReleaseMeaning.arguments c d (instance d xs base) (map id xs) /\ ReleaseMeaning.fresh c d (instance d xs base).
Proof. intros P L V OK B;destruct (disjoint_mask _ _ OK) as [Unique Apart];split.
 - unfold ReleaseMeaning.arguments;rewrite P,length_map,size_params;split;[reflexivity|].
   intros k j p J D;rewrite nth_error_map in J;destruct (nth_error xs k) as [x|] eqn:X;try discriminate.
   inversion J;subst j;destruct (descriptor_at 0 xs k x X) as [q [Q S]];rewrite Q in D;inversion D;subst p.
   pose proof ((proj1 (Forall_forall _ _) V) _ (nth_error_In _ _ X)) as Z.
   destruct x as [z i a|z i m v e];destruct Z as [Z H];cbn [id];rewrite Z;cbn;split;auto.
   + destruct S as [j [Hj [-> Q']]];cbn;rewrite MacroInstance.public_name by exact Hj;now rewrite Q'.
   + apply (value_at _ _ _ X).
 - constructor;cbn [instance ReleaseMeaning.rename_atom ReleaseMeaning.operands ReleaseMeaning.frame].
   + intros a b A D E;unfold MacroInstance.rename in E.
     destruct (Nat.ltb_spec0 a (length (atoms xs))) as [I|I],(Nat.ltb_spec0 b (length (atoms xs))) as [J|J].
     * apply (proj1 (NoDup_nth _ 0) Unique);auto.
     * pose proof (all_atoms _ _ V _ (nth_In (atoms xs) 0 I));unfold threshold in B;lia.
     * pose proof (all_atoms _ _ V _ (nth_In (atoms xs) 0 J));unfold threshold in B;lia.
     * lia.
   + intros k a A;unfold ReleaseMeaning.deps in A;rewrite P in A.
     apply in_seq;unfold limit;rewrite Nat.add_0_l;pose proof (params_scope 0 xs L _ _ A);lia.
   + intros k a A U;destruct (lt_dec a (length (atoms xs))) as [I|I].
     * rewrite MacroInstance.public_name in U by exact I.
       destruct (nth_error xs k) as [x|] eqn:X.
       2:{ unfold values,MacroInstance.fallback in U;apply nth_error_None in X;rewrite (@nth_overflow _ (map arg xs) k (Scoped.symbol 0)) in U by (rewrite length_map;lia);contradiction. }
       rewrite (value_at _ _ _ X) in U;destruct x as [z i b|z i m v e];[contradiction|].
       pose proof ((proj1 (Forall_forall _ _) V) _ (nth_error_In _ _ X)) as [_ F].
       assert (T:ScopeMasks.bit v (nth a (atoms xs) 0)=true)
        by (apply F;[apply (all_atoms _ _ V),nth_In,I|exact U]).
       destruct (descriptor_at 0 _ _ _ X) as [q [Q _]];unfold ReleaseMeaning.deps;rewrite P,(nth_error_nth _ _ _ Q).
       apply OperatorTable.member;split;[lia|exact (Apart _ _ _ _ _ _ I (nth_error_In _ _ X) T)].
     * rewrite MacroInstance.private_name in U by lia.
       pose proof (MacroInstance.argument_bound (ReleaseMeaning.deps c) (atoms xs) (map arg xs) k _ U).
       unfold threshold in B;lia. Qed.
Print Assumptions application_tracks.
Print Assumptions call_frame.

(** Compute the caller's scoped values at each byte-level unifier address.
    Any larger common base may be used for all calls in a finite prefix. *)
Theorem decoded_call ops layout flags provable descriptors ret words n program goal hyps c d xs t base :
 OperatorTable.dictionary ops->
 SchemaRead.decoded ops layout flags provable false descriptors ret words n=Some(program,goal,hyps)->
 n=length (atoms xs)->ReleaseMeaning.parameters d=params 0 xs ->n<=55->
 Forall (placed c) xs->ScopeMasks.check ScopeMasks.empty (map step xs)=Some t->
 threshold c xs<=base->
 let ds:=ReleaseMeaning.deps c in let arguments:=values xs in
 let target:=MacroInstance.scan ds 55 (fun i=>nth i (atoms xs) 0) arguments program MacroInstance.initial in
 let source:=MacroInstance.scan (ReleaseMeaning.deps d) 55 (fun i=>i) Scoped.formal program MacroInstance.initial in
 MacroInstance.high target<=base ->
 ReleaseMeaning.arguments c d (instance d xs base) (map id xs) /\ ReleaseMeaning.fresh c d (instance d xs base) /\
 forall i,ScopedAlpha.equivalent ds (MacroInstance.values target i)
   (Scoped.instance (ReleaseMeaning.rename_atom (instance d xs base)) arguments (MacroInstance.values source i))=true.
Proof. intros Dic R -> D L V M B ds args target source Q.
 destruct (call_frame _ _ _ _ _ D L V M B) as [A F];split;[exact A|split;[exact F|]].
 assert (T:MacroInstance.together ds (MacroInstance.rename (atoms xs) base) args MacroInstance.initial MacroInstance.initial)
 by (split;reflexivity).
 apply (proj2 (MacroInstance.scan_pair ds (ReleaseMeaning.deps d) 55 55 (atoms xs) args base program
   _ _ (SchemaRead.source_declaration _ _ _ _ _ _ _ _ _ _ _ Dic R) T Q L)). Qed.

(** The host requires literal equality of bound operands in a congruence.
    Both sides can therefore open the same template with one fresh renaming. *)
Theorem same_head ds (es:nat->Scoped.expr) a b body names left right floor :
 MacroInstance.sealed (length names) body->length left=length right->
 let xs:=map es left in let ys:=map es right in
 es a=MacroInstance.opens body names (max floor (MacroInstance.pool ds names xs)) xs ->
 es b=MacroInstance.opens body names (max floor (MacroInstance.pool ds names ys)) ys ->
 ConversionReplay.operand_views ds es a b (combine left right).
Proof. intros S L xs ys A B.
 set (common:=max (MacroInstance.pool ds names xs) (MacroInstance.pool ds names ys)).
 apply (ConversionReplay.shared _ _ _ _ _ body (MacroInstance.rename names common)
  (MacroInstance.fallback xs) (MacroInstance.fallback ys)).
 - rewrite A;apply MacroInstance.opens_agree;[exact S|apply Nat.le_max_r|apply Nat.le_max_l|intro;apply ScopedAlpha.reflex].
 - rewrite B;apply MacroInstance.opens_agree;[exact S|apply Nat.le_max_r|apply Nat.le_max_r|intro;apply ScopedAlpha.reflex].
 - intro k;unfold xs,ys,MacroInstance.fallback;destruct (nth_error left k) as [x|] eqn:E.
   + assert (k<length right) by (rewrite <-L;apply nth_error_Some;congruence).
     destruct (nth_error right k) as [y|] eqn:R;[|apply nth_error_None in R;lia].
     right;exists x,y;rewrite (nth_error_nth _ _ _ (eq_trans (nth_error_map es _ _) (f_equal (option_map es) E))),
       (nth_error_nth _ _ _ (eq_trans (nth_error_map es _ _) (f_equal (option_map es) R))).
     split;[|auto];clear -E R;revert right k E R;induction left as [|i rest IH];intros [|j tail] [|k];cbn;try discriminate;
     intros M N;[inversion M;inversion N;now left|right;now apply (IH tail k)].
   + left;apply nth_error_None in E;rewrite !nth_overflow by (rewrite length_map;lia);reflexivity. Qed.
Print Assumptions decoded_call.
Print Assumptions same_head.

Lemma rename_injective keys base (private:nat->bool) :
 (forall a,In a keys->a<base)->
 (forall i j,i<length keys->j<length keys->private i=true->nth i keys 0=nth j keys 0->i=j)->
 forall i j,private i=true->MacroInstance.rename keys base i=MacroInstance.rename keys base j->i=j.
Proof. intros B D i j P;unfold MacroInstance.rename.
 destruct (Nat.ltb_spec0 i (length keys)) as [I|I],(Nat.ltb_spec0 j (length keys)) as [J|J].
 - apply D;assumption.
 - specialize (B _ (nth_In keys 0 I));lia.
 - specialize (B _ (nth_In keys 0 J));lia.
 - lia. Qed.
Lemma private_suffix keys ps i j : NoDup ps->(forall a,In a ps->~In a keys)->
 i<length (keys++ps)->j<length (keys++ps)->length keys<=i->
 nth i (keys++ps) 0=nth j (keys++ps) 0 ->i=j.
Proof. intros D X I J B E;rewrite length_app in I,J;rewrite app_nth2 in E by lia.
 destruct (lt_dec j (length keys)) as [L|L].
 - rewrite app_nth1 in E by lia;exfalso;apply (X _ (nth_In ps 0 (n:=i-length keys) ltac:(lia)));
   rewrite E;apply nth_In,L.
 - rewrite app_nth2 in E by lia.
   assert (i-length keys=j-length keys) by (apply (proj1 (NoDup_nth _ 0) D);lia || exact E);lia. Qed.

(** The left side of an unfold chooses fresh names. The offered expression
    supplies actual MM0 dummies checked by matchDefinition. Private names
    of nested definitions still lie above both finite sets of raw names. *)
Theorem matched_open ds (es:nat->Scoped.expr) a m op pub priv xs lo hi :
 OperatorTable.sound op->OperatorTable.atoms (OperatorTable.spec op)=length pub->
 NoDup priv->(forall n,In n priv->~In n pub)->
 (forall n k,In n priv->~In n (Scoped.uses ds (MacroInstance.fallback xs k)))->
 MacroInstance.pool ds pub xs<=lo->MacroInstance.pool ds (pub++priv) xs<=hi->
 es a=MacroInstance.opens (OperatorTable.body op) pub lo xs->
 ScopedAlpha.equivalent ds (es m) (MacroInstance.opens (OperatorTable.body op) (pub++priv) hi xs)=true->
 ConversionReplay.opened ds es a m.
Proof. intros S K D Dis Fresh L R A M;unfold ConversionReplay.opened.
 exists (es a),(MacroInstance.opens (OperatorTable.body op) (pub++priv) hi xs);
 split;[apply ScopedAlpha.reflex|split;[exact M|]].
 apply (ConversionReplay.expand ds _ _ _ (OperatorTable.body op) (MacroInstance.fallback xs)
   (MacroInstance.rename pub lo) (MacroInstance.rename (pub++priv) hi)
   (OperatorTable.dependencies (OperatorTable.spec op)) (OperatorTable.result (OperatorTable.spec op))
   (fun i=>length pub<=?i) (fun _=>True));cbn [ConversionReplay.pair_expr];try exact I.
 - exact A.
 - reflexivity.
 - auto.
 - exact S.
 - intros i I;apply Nat.leb_gt;rewrite <-K;exact (proj1 (proj1 (OperatorTable.member _ _ _) I)).
 - intros i _ P;apply Nat.leb_gt in P;rewrite !MacroInstance.public_name by (rewrite ?length_app;lia).
   symmetry;apply app_nth1,P.
 - intros i j _ _;eapply rename_injective;[intros n N;pose proof (MacroInstance.public_bound ds pub xs _ N);lia|].
   intros x y X Y P;apply Nat.leb_le in P;lia.
 - intros i j _ _;eapply rename_injective;[intros n N;pose proof (MacroInstance.public_bound ds (pub++priv) xs _ N);lia|].
   intros x y X Y P E;eapply private_suffix;eauto;now apply Nat.leb_le.
 - intros i k x _ P U;apply Nat.leb_le in P;rewrite MacroInstance.private_name by lia.
   pose proof (MacroInstance.argument_bound ds pub xs k _ U) as Bound.
   split;[lia|];destruct (lt_dec i (length (pub++priv))) as [I|I].
   + rewrite MacroInstance.public_name,app_nth2 by lia;intro Eq;subst x;assert (J:i-length pub<length priv) by (rewrite length_app in I;lia).
     exact (Fresh _ k (nth_In priv 0 J) U).
   + rewrite MacroInstance.private_name by lia;pose proof (MacroInstance.argument_bound ds (pub++priv) xs k _ U);lia. Qed.
Print Assumptions matched_open.
