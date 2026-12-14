From Stdlib Require Import Arith.PeanoNat Lists.List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactViews CompactMachine CompactScope ParallelJudgments.
From PTSrk.ExplicitPTS.research Require Import AdaptiveMarker RadixCatalog RadixOperands RadixFile.
Import ListNotations.
Set Implicit Arguments.

(** A declaration directory returns the domain slot; its codomain is the
    next slot. A request at a use takes the source slot of its argument and
    the target slot of the cited declaration. *)
Definition slots := option (nat*nat).
Definition address_directory := nat -> option nat.
Definition connect (body domain:option nat) : slots :=
 match body,domain with Some i,Some j=>Some(i,j)|_,_=>None end.
Record layout := Layout { after:nat; source:option nat; links:list slots }.
Fixpoint assign (c:code) (start:nat) (D:address_directory) : layout :=
 match c with
 | occurrence _|sort_code _=>Layout start None []
 | product_code l r=>
     let a:=assign l start D in let b:=assign r (after a) D in
     Layout (after b) None (links a++links b)
 | lambda_code l _ r=>
     let a:=assign l start D in let b:=assign r (after a) D in
     Layout (after b) None (None::None::links a++links b)
 | application_code _ _ l r=>
     let a:=assign l (S start) D in let b:=assign r (after a) D in
     Layout (after b) (Some start) (None::None::links a++links b)
 | cast_code l r _ _=>
     let a:=assign l start D in let b:=assign r (after a) D in
     Layout (after b) None (None::None::None::None::links a++links b)
 | use_code i arg=>
     let a:=assign arg start D in let domain:=D i in
     Layout (after a) (option_map S domain) (connect (source a) domain::links a)
 end.

(** These counts inspect constructors only and never construct marked text. *)
Fixpoint inline_count (c:code) :=
 match c with occurrence _|sort_code _=>0 |use_code _ a=>inline_count a
 |application_code _ _ a b=>S (inline_count a+inline_count b)
 |product_code a b|lambda_code a _ b|cast_code a b _ _=>inline_count a+inline_count b end.
Definition declared_count (t:tree) := match t with node prod_tag _ _=>2 | _=>0 end.
Lemma inline_length c : length(inline_operands c)=inline_count c.
Proof. induction c; cbn [inline_count inline_operands length];rewrite ?length_app;congruence. Qed.
Lemma declared_length t : length(declared_operands t)=declared_count t.
Proof. destruct t as [r|i|k|[| |] a b];reflexivity. Qed.
Lemma assign_count c : forall base D,after(assign c base D)=base+inline_count c.
Proof. induction c;intros base D;cbn [assign after inline_count];rewrite ?IHc,?IHc2,?IHc1;lia. Qed.

Record file_layout := FileLayout { count:nat; directory:address_directory; request_links:list slots }.
Definition install (D:address_directory) i domain :=
 fun j=>if j=?i then domain else D j.
Fixpoint assign_file (f:library) (base:nat) : file_layout :=
 match f with
 | empty_lib=>FileLayout 0 (fun _=>None) []
 | next_entry prev c t=>
     let start:=base+declared_count t in
     let prior:=assign_file prev (start+inline_count c) in
     let annotated:=assign c start (directory prior) in
     let domain:=match t with node prod_tag _ _=>Some base | _=>None end in
     FileLayout (S(count prior)) (install (directory prior) (count prior) domain)
       (None::links annotated++request_links prior)
 end.

(** [region] locates a slice of the one file-wide catalog. It accounts for
    duplicate operand trees by their actual positions. *)
Definition region {A} (pool:list A) base xs :=
 forall i x,nth_error xs i=Some x -> nth_error pool (base+i)=Some x.
Lemma regions {A} (pool:list A) base xs ys : region pool base (xs++ys) ->
 region pool base xs /\ region pool (base+length xs) ys.
Proof.
 intros R;split;intros i x E.
 - apply R;rewrite nth_error_app1;[exact E|apply nth_error_Some;congruence].
 - replace (base+length xs+i) with (base+(length xs+i)) by lia;apply R.
   rewrite nth_error_app2 by lia;now replace (length xs+i-length xs) with i by lia.
Qed.
Lemma region_tail {A} (pool:list A) b x xs : region pool b (x::xs) ->
 nth_error pool b=Some x /\ region pool (S b) xs.
Proof.
 intros R;split;[replace b with (b+0) by lia;apply R;reflexivity|].
 intros i y H;replace (S b+i) with (b+S i) by lia;apply R;exact H.
Qed.
Definition names_source pool q slot :=
 match q with descriptor _ (Some(beta b _))=>exists i,slot=Some i /\ nth_error pool i=Some(mark 0 b)
 | _=>True end.
Definition names_request pool q edge :=
 match q with wants_type src (statement_field _) t=>match src with
  | descriptor _ (Some(beta b _))=>exists i j,edge=Some(i,j) /\
    nth_error pool i=Some(mark 0 b) /\ nth_error pool j=Some(embed t)
  | _=>True end
 | _=>True end.
Definition names_directory pool (G:bank) (D:address_directory) :=
 forall id a b,G id=node prod_tag a b -> exists i,D id=Some i /\
 nth_error pool i=Some(embed a) /\ nth_error pool (S i)=Some(mark 0 b).

Lemma connect_correct pool q x j t dest :
 names_source pool q x -> nth_error pool j=Some(embed t) ->
 names_request pool (wants_type q (statement_field dest) t) (connect x (Some j)).
Proof.
 destruct q as [o [[p|n p|b v]|]|rk];cbn [names_source names_request];auto.
 intros [i [-> I]] J;exists i,j;auto.
Qed.

Lemma assign_correct c : forall base pool D h L G,
 region pool base (inline_operands c) -> names_directory pool G D ->
 let a:=assign c base D in let p:=plan_code c h L G in
 names_source pool (classifier p) (source a) /\
 Forall2 (names_request pool) (obligations p) (links a).
Proof.
  induction c;intros base pool D h L G Region Dir;cbv zeta.
  - split;[|constructor]. cbn [plan_code classifier];destruct name;
      cbn [read_occ names_source];try exact I. destruct (_ <? _);exact I.
  - split;[exact I|constructor].
  - destruct (regions _ _ Region) as [Left Right];rewrite inline_length,<-(@assign_count c1 base D) in Right.
    destruct (IHc1 _ _ _ h L G Left Dir) as [_ A].
    destruct (IHc2 _ _ _ (S h) (store L h (erasure (plan_code c1 h L G))) G Right Dir) as [_ B].
    split;[exact I|now apply Forall2_app].
  - destruct (regions _ _ Region) as [Left Right];rewrite inline_length,<-(@assign_count c1 base D) in Right.
    destruct (IHc1 _ _ _ h L G Left Dir) as [_ X].
    destruct (IHc2 _ _ _ (S h) (store L h (erasure (plan_code c1 h L G))) G Right Dir) as [_ Y].
    split;[exact I|]. do 2 (constructor;[exact I|]);now apply Forall2_app.
  - destruct (region_tail Region) as [Here Tail];destruct (regions _ _ Tail) as [Left Right].
    rewrite inline_length,<-(@assign_count c1 (S base) D) in Right.
    destruct (IHc1 _ _ _ h L G Left Dir) as [_ X], (IHc2 _ _ _ h L G Right Dir) as [_ Y].
    split;[exists base;auto|]. do 2 (constructor;[exact I|]);now apply Forall2_app.
  - destruct (regions _ _ Region) as [Left Right];rewrite inline_length,<-(@assign_count c1 base D) in Right.
    destruct (IHc1 _ _ _ h L G Left Dir) as [_ X],(IHc2 _ _ _ h L G Right Dir) as [_ Y].
    split;[exact I|]. do 4 (constructor;[exact I|]);now apply Forall2_app.
  - destruct (IHc _ _ _ h L G Region Dir) as [A X];cbn [plan_code assign].
    destruct (G id) as [r|u|k|[| |] a b] eqn:E;
      try (split;[exact I|constructor;[exact I|exact X]]).
    destruct (Dir id a b E) as [j [E0 [Dom Body]]];cbn [classifier source links obligations];rewrite E0.
    split;[exists (S j);auto|constructor;[eapply connect_correct;eassumption|exact X]].
Qed.

Theorem file_slots f : forall base pool, region pool base (file_operands f) ->
 let s:=assign_file f base in count s=ParallelJudgments.entries f /\
 names_directory pool (declarations f) (directory s) /\
 Forall2 (names_request pool) (requests f) (request_links s).
Proof.
 induction f as [|prev IH c t];intros base pool R;cbv zeta.
 - split;[reflexivity|split;[intros id a b E;discriminate|constructor]].
 - cbn [file_operands] in R;destruct (regions _ _ R) as [Decl Rest].
   destruct (regions _ _ Rest) as [Inline Prior].
   rewrite declared_length in Inline,Prior;rewrite inline_length in Prior.
   destruct (IH _ pool Prior) as [Count [Directory Tail]].
   destruct (@assign_correct c _ pool _ 0 blank_bank _ Inline Directory) as [_ Code].
   cbn [assign_file count directory request_links requests declarations ParallelJudgments.entries].
   rewrite Count; split;[reflexivity|split].
   + intros id a b E;unfold install,store in *;destruct (_ =? _) eqn:At.
     * subst t;cbn [declared_operands] in Decl;destruct (region_tail Decl) as [Here Rest0].
       destruct (region_tail Rest0) as [Next _];exists base;auto.
     * now apply (Directory id).
   + constructor;[exact I|now apply Forall2_app].
Qed.

Lemma aligned_at {A B} (R:A->B->Prop) xs ys : Forall2 R xs ys ->
 forall i x,nth_error xs i=Some x -> exists y,nth_error ys i=Some y /\ R x y.
Proof.
 induction 1;intros [|i] a E;try discriminate.
 - injection E as <-;eexists;split;[reflexivity|assumption].
 - cbn [nth_error] in *;eauto.
Qed.

Theorem beta_addresses f k o b v j t :
 nth_error (requests f) k=Some(wants_type (descriptor o (Some(beta b v))) (statement_field j) t) ->
 exists body_id target_id,nth_error (request_links(assign_file f 0)) k=Some(Some(body_id,target_id)) /\
   nth_error (file_operands f) body_id=Some(mark 0 b) /\
   nth_error (file_operands f) target_id=Some(embed t).
Proof.
  intro E;assert (R:region (file_operands f) 0 (file_operands f)) by (intros i x H;exact H).
  destruct (@file_slots f 0 _ R) as [_ [_ Links]].
  destruct (@aligned_at _ _ _ _ _ Links k _ E) as [edge [At [u [w [-> [U V]]]]]].
  exists u,w;auto.
Qed.

(** The reserved symbol in a marked operand is distinct from every lifted
    literal symbol, including literal zero. Compute its presence once per
    operand and retain the result at that operand's address. *)
Fixpoint contains_marker (t:tree) : bool :=
 match t with
 | symbol 0=>true
 | node _ l r=>contains_marker l || contains_marker r
 | _=>false end.
Definition present {A} (p:option A) := match p with Some _=>true|None=>false end.
Lemma embedded_marker_absent t : contains_marker (embed t)=false.
Proof. induction t;cbn [contains_marker embed];try reflexivity;now rewrite IHt1,IHt2. Qed.
Lemma marked_presence b : forall k,contains_marker (mark k b)=present (first k b).
Proof.
 induction b as [r|i|i|o a A b B];intro k;cbn [mark first contains_marker embed];try reflexivity.
 - destruct (Nat.compare_spec i k) as [->|L|G].
   + now rewrite Nat.eqb_refl.
   + rewrite (proj2 (Nat.eqb_neq i k)) by lia;reflexivity.
   + rewrite (proj2 (Nat.eqb_neq i k)) by lia;reflexivity.
 - rewrite A,B;destruct (first k a),(first (under o k) b);reflexivity.
Qed.
Definition body_flags := map contains_marker.
Lemma flag_at pool i b : nth_error pool i=Some(mark 0 b) ->
 nth i (body_flags pool) false=present(first 0 b).
Proof.
 intro At;unfold body_flags;rewrite <-marked_presence.
 apply nth_error_nth;now rewrite nth_error_map,At.
Qed.
(** Minimum ambient depth required by an erased term. At a binder the
    right child's depth decreases by one. A use or application records its
    argument's closure bit when that child returns. *)
Definition combine_depth (o:op) a b :=
 Nat.max a (match o with app_tag=>b | _=>pred b end).
Fixpoint required_depth t := match t with
 | index i=>S i | node o a b=>combine_depth o (required_depth a) (required_depth b)
 | _=>0 end.
Lemma required_exact t : forall h, required_depth t<=h <-> closed h t.
Proof.
 induction t as [r|i|i|o a A b B];intro h;cbn [required_depth closed];try lia.
 rewrite <-A,<-B;destruct o;unfold combine_depth,under;lia.
Qed.
Record closure_layout := ClosureLayout {
 erase_depth:nat; classifier_argument_closed:bool; argument_flags:list bool }.
Fixpoint argument_layout c := match c with
 | occurrence name=>ClosureLayout (required_depth name) false []
 | sort_code _=>ClosureLayout 0 false []
 | product_code l r=>
     let a:=argument_layout l in let b:=argument_layout r in
     ClosureLayout (combine_depth prod_tag (erase_depth a) (erase_depth b)) false
       (argument_flags a++argument_flags b)
 | lambda_code l _ r=>
     let a:=argument_layout l in let b:=argument_layout r in
     ClosureLayout (combine_depth lam_tag (erase_depth a) (erase_depth b)) false
       (false::false::argument_flags a++argument_flags b)
 | application_code _ _ l r=>
     let a:=argument_layout l in let b:=argument_layout r in
     ClosureLayout (combine_depth app_tag (erase_depth a) (erase_depth b)) (erase_depth b=?0)
       (false::false::argument_flags a++argument_flags b)
 | cast_code l r _ _=>
     let a:=argument_layout l in let b:=argument_layout r in
     ClosureLayout (erase_depth a) false (false::false::false::false::argument_flags a++argument_flags b)
 | use_code _ arg=>
     let a:=argument_layout arg in ClosureLayout (erase_depth a) (erase_depth a=?0)
       (classifier_argument_closed a::argument_flags a)
 end.
Definition source_closure q bit :=
 match q with descriptor _ (Some(beta _ v))=>bit=(required_depth v=?0)|_=>True end.
Definition request_closure r bit :=
 match r with wants_type q (statement_field _) _=>source_closure q bit|_=>True end.
Lemma argument_layout_exact c : forall h L G,
 let p:=plan_code c h L G in let a:=argument_layout c in
 erase_depth a=required_depth (erasure p) /\ source_closure (classifier p) (classifier_argument_closed a) /\
 Forall2 request_closure (obligations p) (argument_flags a).
Proof.
 induction c;intros h L G;cbv zeta.
 - split;[reflexivity|split;[|constructor]];destruct name;
     cbn [plan_code classifier read_occ source_closure];try exact I.
   destruct (_ <? _);exact I.
 - repeat split;constructor.
 - destruct (IHc1 h L G) as [LeftDepth [_ X]],
     (IHc2 (S h) (store L h (erasure (plan_code c1 h L G))) G) as [RightDepth [_ Y]].
   cbn [argument_layout plan_code erase_depth erasure required_depth];rewrite LeftDepth,RightDepth.
   split;[reflexivity|split;[exact I|now apply Forall2_app]].
 - destruct (IHc1 h L G) as [LeftDepth [_ X]],
     (IHc2 (S h) (store L h (erasure (plan_code c1 h L G))) G) as [RightDepth [_ Y]].
   cbn [argument_layout plan_code erase_depth erasure required_depth];rewrite LeftDepth,RightDepth.
   split;[reflexivity|split;[exact I|]].
   do 2 (constructor;[exact I|]);now apply Forall2_app.
 - destruct (IHc1 h L G) as [LeftDepth [_ X]],(IHc2 h L G) as [RightDepth [_ Y]].
   cbn [argument_layout plan_code erase_depth erasure required_depth];rewrite LeftDepth,RightDepth.
   split;[reflexivity|split;[reflexivity|]].
   do 2 (constructor;[exact I|]);now apply Forall2_app.
 - destruct (IHc1 h L G) as [LeftDepth [_ X]],(IHc2 h L G) as [RightDepth [_ Y]].
   split;[exact LeftDepth|split;[exact I|]].
   do 4 (constructor;[exact I|]);now apply Forall2_app.
 - destruct (IHc h L G) as [LeftDepth [RightDepth X]];cbn [plan_code argument_layout];
     destruct (G id) as [r|i|k|[| |] l r];
     cbn [classifier erasure obligations erase_depth required_depth classifier_argument_closed argument_flags source_closure combine_depth].
   all:split;[exact LeftDepth|split];try exact I;try exact (f_equal (fun d=>d=?0) LeftDepth);
     constructor;[first [exact RightDepth|exact I]|exact X].
Qed.
Fixpoint file_arguments f :=
 match f with empty_lib=>[]|next_entry p c _=>false::argument_flags (argument_layout c)++file_arguments p end.
Lemma file_arguments_exact f : Forall2 request_closure (requests f) (file_arguments f).
Proof.
 induction f;[constructor|]. constructor;[exact I|].
 apply Forall2_app;[apply (proj2 (proj2 (argument_layout_exact _ _ _ _)))|assumption].
Qed.

Definition flagged_application (cache:prepared) body_id target_id v (marked arg_closed:bool) :=
 if marked then if arg_closed then equal_queries cache body_id target_id v v else false
 else equal_queries cache body_id target_id (rank 0) (rank 0).
Lemma cached_application pool cache i j b t v : nth_error pool i=Some(mark 0 b) ->
 flagged_application cache i j v (nth i (body_flags pool) false) (required_depth v=?0)=
 catalog_application cache i j b t v.
Proof.
 intro H;rewrite (@flag_at pool i b H);unfold catalog_application,flagged_application.
 destruct (first 0 b);[|reflexivity]. cbn [present].
 destruct (Nat.eqb_spec (required_depth v) 0) as [Depth|Depth], (closed_dec 0 v) as [Closed|Open];try reflexivity.
 - exfalso;apply Open,required_exact;lia.
 - apply required_exact in Closed;lia.
Qed.
Definition addressed_bit (flags:list bool) (cache:prepared) (r:request) (edge:slots) (arg_closed:bool) :=
 match r with
 | wants_type (descriptor _ (Some (beta _ v))) (statement_field _) _ =>
    match edge with Some(i,j)=>flagged_application cache i j v (nth i flags false) arg_closed
                  | None=>false end
 | _=>bit_of r end.
Fixpoint all_bits flags cache rs es cs :=
 match rs,es,cs with [],[],[]=>true
 | r::xs,e::ys,c::zs=>addressed_bit flags cache r e c && all_bits flags cache xs ys zs
 | _,_,_=>false end.
Definition evaluate (make_catalog:list tree->prepared) f :=
 if scoped_file f then let pool:=file_operands f in
   let flags:=body_flags pool in
   all_bits flags (make_catalog pool) (requests f) (request_links(assign_file f 0)) (file_arguments f)
 else false.

Definition scoped_target r :=
 match r with wants_type _ (statement_field _) t=>closed 0 t | _=>True end.
Lemma file_targets f : scoped_file f=true -> Forall scoped_target (requests f).
Proof.
 intros S;apply Forall_forall;intros [src|src dest t|a b|v] H;try exact I.
 destruct dest;try exact I;eapply request_domain_closed;eassumption.
Qed.
Lemma addressed_agrees pool r e c : names_request pool r e -> scoped_target r -> request_closure r c ->
 addressed_bit (body_flags pool) (prepare pool) r e c=indexed_bit pool (prepare pool) r.
Proof.
 destruct r as [src|src dest t|a b|v];try reflexivity.
 destruct src as [o [[x|n x|b v]|]|rk];try reflexivity.
 destruct dest;try reflexivity.
 intros [i [j [-> [I J]]]] C ->;cbn [addressed_bit indexed_bit];cbn [scoped_target] in C.
 destruct (closed_dec 0 t);[|contradiction].
 destruct (address_member _ _ (nth_error_In _ _ I)) as [u [U MU]],
          (address_member _ _ (nth_error_In _ _ J)) as [z [Z MZ]].
 rewrite (@cached_application pool (prepare pool) i j b t v I),U,Z;apply Bool.eq_true_iff_eq.
 now rewrite (@catalog_application_exact pool i j b t v I J C),
             (@catalog_application_exact pool u z b t v MU MZ C).
Qed.

Lemma all_bits_agree pool rs es : Forall2 (names_request pool) rs es -> Forall scoped_target rs ->
 forall cs,Forall2 request_closure rs cs ->
 all_bits (body_flags pool) (prepare pool) rs es cs=forallb (indexed_bit pool (prepare pool)) rs.
Proof.
 induction 1;intros F cs Info;inversion Info;subst;[reflexivity|]. inversion F;subst;cbn [all_bits forallb].
 rewrite addressed_agrees,IHForall2 by assumption;reflexivity.
Qed.
Theorem evaluate_agrees make_catalog f :
 make_catalog (file_operands f)=prepare (file_operands f) ->
 evaluate make_catalog f=RadixFile.evaluate make_catalog f.
Proof.
 intro C;unfold evaluate,RadixFile.evaluate.
 destruct (scoped_file f) eqn:S;[|reflexivity]. rewrite C.
 assert (R:region (file_operands f) 0 (file_operands f)) by (intros i t E;exact E).
 destruct (@file_slots f 0 _ R) as [_ [_ Links]].
 apply all_bits_agree;[exact Links|now apply file_targets|apply file_arguments_exact].
Qed.
Print Assumptions file_slots.
Print Assumptions beta_addresses.
Print Assumptions flag_at.
Print Assumptions file_arguments_exact.
Print Assumptions evaluate_agrees.
