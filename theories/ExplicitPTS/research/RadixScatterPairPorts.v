From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts
 RadixScatterPair RadixReplyTraversal.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** A closed directory carries exactly one site word for each parent in
    requester-home order. The proof uses the same tree index for the
    directory and the row bank but they are distinct linear port terms. *)
Definition child:=(bool*bytes)%type.
Inductive layout:Set:=
 | Cell (l r:child)(site:bytes) | Cat (l r:layout).
Definition data (x:child):=fst x::snd x.
Fixpoint values t:=match t with
 |Cell l r _=>Leaf(data l,data r)|Cat l r=>Fork(values l)(values r) end.
Fixpoint output t :rope(cursor bytes):=match t with
 |Cell l r s=>let k:=snd r++snd l in Leaf(k,k++s)
 |Cat l r=>Fork(output l)(output r) end.
Fixpoint sites t:=match t with Cell _ _ s=>Leaf s|Cat l r=>Fork(sites l)(sites r) end.
Definition fixed width (t:layout) :=Forall (fun p:bytes*bytes=>length(fst p)=S width /\ length(snd p)=S width)(seq_of(values t)).
Inductive request:Set:=
 | Start(t:layout) | Inspect(t:layout)
 | Open(x:child)(next:option child)(k v:bytes)
 | Skip(x:child)(next:option child)(k v:bytes)
 | Unmark(x:child)(next:option child)(k v:bytes)
 | Reverse(xs acc:bytes)(next:option child)(k v:bytes)
 | Pour(xs:bytes)(next:option child)(k v:bytes).
Definition result:=rope(cursor bytes).
Definition join (_:unit):result->result->result:=@Fork(cursor bytes).
Definition act(q:request):action request unit result:=match q with
 | Start t=>Again(Inspect t)
 | Inspect(Cell l r site)=>Again(Open l (Some r) [] site)
 | Inspect(Cat l r)=>ForkJobs tt (Start l)(Start r)
 | Open x n k v=>Again(Skip x n k v)
 | Skip x n k v=>Again(Unmark x n k v)
 | Unmark x n k v=>Again(Reverse(snd x) [] n k v)
 | Reverse [] a n k v=>Again(Pour a n k v)
 | Reverse (b::bs) a n k v=>Again(Reverse bs (b::a) n k v)
 | Pour(b::bs) n k v=>Again(Pour bs n (b::k)(b::v))
 | Pour [] (Some x) k v=>Again(Open x None k v)
 | Pour [] None k v=>Emit(Leaf(k,v))
 end.

Lemma pour_go xs next k v : forall d w z,
 finishes act join (Job(Pour [] next (rev xs++k)(rev xs++v))) d w z ->
 finishes act join (Job(Pour xs next k v))(length xs+d)(length xs+w)z.
Proof.
 revert k v;induction xs as [|b xs IH];intros k v d w z G;[exact G|].
 cbn [length Nat.add];apply again_run with (u:=Pour xs next(b::k)(b::v));[reflexivity|].
 apply IH;cbn [rev] in G;rewrite <-!app_assoc in G;exact G.
Qed.
Lemma reverse_go xs acc n k v d w z :
 finishes act join (Job(Pour(rev xs++acc)n k v))d w z ->
 finishes act join (Job(Reverse xs acc n k v))(S(length xs+d))(S(length xs+w))z.
Proof.
 revert acc;induction xs as [|b xs IH];intros acc G.
 - eapply again_run;[reflexivity|exact G].
 - apply again_run with (u:=Reverse xs (b::acc)n k v);[reflexivity|].
   apply IH;cbn [rev] in G;rewrite <-app_assoc in G;exact G.
Qed.
Lemma one_word x n k v d w z :
 finishes act join (Job(Pour [] n (snd x++k)(snd x++v))) d w z ->
 finishes act join (Job(Open x n k v))(4+2*length(snd x)+d)(4+2*length(snd x)+w)z.
Proof.
 intro Go;do 3 (eapply again_run;[reflexivity|]).
 pose proof (@pour_go (rev(snd x)) n k v d w z) as P;rewrite rev_involutive,length_rev in P.
 pose proof (@reverse_go (snd x) [] n k v (length(snd x)+d)(length(snd x)+w) z)as R;rewrite app_nil_r in R.
 specialize (R (P Go));replace (S(length(snd x)+(length(snd x)+d))) with (S(2*length(snd x)+d)) in R by lia.
 replace (S(length(snd x)+(length(snd x)+w))) with (S(2*length(snd x)+w)) in R by lia.
 cbn [Nat.add] in *;exact R.
Qed.
Theorem execute t width : fixed width t -> exists d w,
 finishes act join (Job(Start t))d w (output t) /\
 d<=4*height(values t)+12+4*width /\ w+4<=(16+4*width)*leaves(values t).
Proof.
 induction t as [[a l][b r] s|l L r R];intro Width.
 - inversion Width as [|? ? [WL WR] _];cbn [fst snd data length] in WL,WR.
   set (k:=r++l). assert(T:finishes act join (Job(Pour [] None k (k++s))) 1 1 (Leaf(k,k++s)))
     by (apply emit_run;reflexivity).
   pose proof (@one_word (b,r) None l (l++s) 1 1 (Leaf(k,k++s)))as B;cbn [snd] in B;unfold k in T,B;rewrite <-app_assoc in T,B;specialize(B T).
   pose proof (@one_word (a,l) (Some(b,r)) [] s (S(4+2*length r+1))(S(4+2*length r+1)) (Leaf(r++l,r++l++s)))as A.
   cbn [snd] in A;rewrite app_nil_r in A;assert (Z:finishes act join (Job(Pour [] (Some(b,r)) l (l++s)))
    (S(4+2*length r+1))(S(4+2*length r+1))(Leaf(r++l,r++l++s))) by (eapply again_run;[reflexivity|exact B]).
   specialize(A Z). do 2 eexists;split;[do 2(eapply again_run;[reflexivity|]);cbn [output snd];rewrite <-app_assoc;exact A|].
   cbn [height leaves values];lia.
 - unfold fixed in Width;apply Forall_app in Width as [WL WR].
   destruct(L WL)as [dl[wl[X [D W]]]],(R WR)as [dr[wr[Y [E V]]]].
   destruct(@fork_run _ _ _ act join (Inspect(Cat l r)) _ _ _ _ _ _ _ _ _ eq_refl X Y)as [d [Go Bound]].
   exists(S d),(S(1+(wl+wr+2)));split;[eapply again_run;[reflexivity|exact Go]|].
   cbn [height leaves values];rewrite Nat.mul_add_distr_l;lia.
Qed.

Inductive cmd:Set:= DirCell | DirFork | Done | Begin | Select | First | Second | ToRank
 | ReadWord(more:bool) | ReadEnd(more:bool) | ReadFlag(more:bool)
 | Flip(more:bool) | Copy(more:bool).
Inductive symbol:Set:=Sort(s:RadixPorts.symbol)|Cmd(s:cmd).
Definition positive s:=match s with Sort a=>RadixPorts.positive a
 |Cmd DirCell|Cmd DirFork|Cmd Done=>true|_=>false end.
Definition flag(b:bool):=if b then 1 else 0.
Definition aux s:=match s with Sort a=>RadixPorts.aux a
 |Cmd DirCell|Cmd Done=>1|Cmd DirFork|Cmd Begin|Cmd First|Cmd Second|Cmd ToRank=>2
 |Cmd Select=>3|Cmd(ReadWord m)|Cmd(ReadFlag m)|Cmd(Copy m)=>3+flag m
 |Cmd(ReadEnd m)|Cmd(Flip m)=>4+flag m end.
Definition v:=@var symbol nat.
Definition args more n:=if more:bool then [v n;v(S n)] else [v n].
Definition z {A:Set}:term symbol A:=node(Sort RadixPorts.EndKey)[].
Definition digit {A:Set} b (tl:term symbol A):=node(Sort(RadixPorts.Digit b))[tl].
Definition cat {A:Set}(l r:term symbol A):=node(Sort RadixPorts.Branch)[l;r].
Definition single {A:Set}(k value:term symbol A):=node(Sort RadixPorts.Single)[k;value].
Definition done_ {A:Set} (x o:term symbol A):=equation(node(Cmd Done)[x])o.
Definition bus {A:Set} (s:cmd)(ws:list(term symbol A)):=node(Cmd s)ws.
Definition spawn:graph symbol nat:=let a:=fun i=>@var symbol(option nat)(Some i) in
 fresh(beside(equation(a 2)(bus Begin[a 0;bus First[var None;a 4]]))
             (equation(a 3)(bus Begin[a 1;var None]))).
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Sort a,Sort b=>option_map(place Sort)(RadixPorts.table a b)
 |Sort RadixPorts.Branch,Cmd Begin=>Some(equation(v 2)(bus Select[v 0;v 1;v 3]))
 |Cmd DirFork,Cmd Select=>Some spawn
 |Cmd DirCell,Cmd Select=>Some(equation(v 1)(bus(ReadWord true)[z;v 0;v 2;v 3]))
 |Sort RadixPorts.Single,Cmd(ReadWord m)=>Some(equation(v 0)(bus(ReadEnd m)([v 1;v 2;v 3]++args m 4)))
 |Sort RadixPorts.EndKey,Cmd(ReadEnd m)=>Some(equation(v 0)(bus(ReadFlag m)([v 1;v 2]++args m 3)))
 |Sort(RadixPorts.Digit _),Cmd(ReadFlag m)=>Some(equation(v 0)(bus(Flip m)([z;v 1;v 2]++args m 3)))
 |Sort(RadixPorts.Digit b),Cmd(Flip m)=>Some(equation(v 0)(bus(Flip m)([digit b(v 1);v 2;v 3]++args m 4)))
 |Sort RadixPorts.EndKey,Cmd(Flip m)=>Some(equation(v 0)(bus(Copy m)([v 1;v 2]++args m 3)))
 |Sort(RadixPorts.Digit b),Cmd(Copy m)=>Some(equation(v 0)(bus(Copy m)([digit b(v 1);digit b(v 2)]++args m 3)))
 |Sort RadixPorts.EndKey,Cmd(Copy true)=>Some(equation(v 2)(bus(ReadWord false)[v 0;v 1;v 3]))
 |Sort RadixPorts.EndKey,Cmd(Copy false)=>Some(done_(single(v 0)(v 1))(v 2))
 |Cmd Done,Cmd First=>Some(equation(v 1)(bus Second[v 0;v 2]))
 |Cmd Done,Cmd Second=>Some(done_(cat(v 1)(v 0))(v 2))
 |Cmd Done,Cmd ToRank=>Some(equation(v 1)(node(Sort RadixPorts.Iterate)[v 0;v 2]))
 |_,_=>None end.
Definition checked p n :=match table p n with None=>true|Some g=>
 positive p && negb(positive n) && conserved(free_names g)(seq 0(aux p+aux n)) &&
 bound_ok g && graph_arity aux g && (size g<=?4) end.
Lemma all_rules p n:checked p n=true.
Proof. destruct p as [p|p],n as [n|n];destruct p,n;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive aux table 4.
Proof.
 intros p n rhs T;pose proof(all_rules p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok.
Qed.

Definition lit:=literal symbol.
Fixpoint word (w:bytes):lit:=match w with []=>Atom(Sort RadixPorts.EndKey)[]
 | b::tl=>Atom(Sort(RadixPorts.Digit b))[word tl] end.
Definition row (x:child):lit:=Atom(Sort RadixPorts.Single)[word [];word(data x)].
Fixpoint rows(t:layout):lit:=match t with
 |Cell l r _=>Atom(Sort RadixPorts.Branch)[row l;row r]
 |Cat l r=>Atom(Sort RadixPorts.Branch)[rows l;rows r] end.
Fixpoint directory (t:rope bytes):lit:=match t with
 |Leaf s=>Atom(Cmd DirCell)[word s]
 |Fork l r=>Atom(Cmd DirFork)[directory l;directory r] end.
Fixpoint packed (t:result):lit:=match t with
 | Leaf(k,x)=>Atom(Sort RadixPorts.Single)[word k;word x]
 | Fork l r=>Atom(Sort RadixPorts.Branch)[packed l;packed r] end.
Definition look q:=match q with Start t=>rows t|Inspect t=>directory(sites t)
 |Open x _ _ _=>row x|Skip _ _ _ _=>word []|Unmark x _ _ _=>word(data x)
 |Reverse xs _ _ _ _|Pour xs _ _ _=>word xs end.
Definition parts (t:layout):list lit:=match t with Cell l r _=>[row l;row r]|Cat l r=>[rows l;rows r] end.
Definition more (n:option child):bool:=if n then true else false.
Definition extra(n:option child):list lit:=match n with Some c=>[row c]|None=>[] end.
Definition op q:=match q with
 | Start t=>Form(Cmd Begin)[directory(sites t)]|Inspect t=>Form(Cmd Select)(parts t)
 | Open _ n k v=>Form(Cmd(ReadWord(more n)))([word k;word v]++extra n)
 | Skip x n k v=>Form(Cmd(ReadEnd(more n)))([word(data x);word k;word v]++extra n)
 | Unmark _ n k v=>Form(Cmd(ReadFlag(more n)))([word k;word v]++extra n)
 | Reverse _ a n k v=>Form(Cmd(Flip(more n)))([word a;word k;word v]++extra n)
 | Pour _ n k v=>Form(Cmd(Copy(more n)))([word k;word v]++extra n) end.
Definition response t:=Atom(Cmd Done)[packed t].
Definition first(_:unit):=Form(Cmd First)[].
Definition second(_:unit)t:=Form(Cmd Second)[packed t].
Definition drawing {A:Set}:=@draw request unit result symbol look op response first second A.
Lemma raised_lit {A:Set} x:raise(@material symbol A x)=material x. Proof. apply sub_material. Qed.
Lemma entered {A:Set} q(o:term symbol A):
 let '(u,w):=advance act q in stage positive table (drawing(Job q)o)w(drawing u o).
Proof.
 destruct q as [t|t|[a xs] n k val|[a xs] n k val|[a xs] n k val|xs acc n k val|xs n k val].
 - destruct t;apply edge;reflexivity.
 - destruct t as [l r s|l r];apply edge;[reflexivity|].
   cbn [drawing draw look op act advance directory sites parts material encounter positive table spawn bus
     agent first kind stored map List.app load nth option_map sub_graph sub_term up].
   rewrite !raised_lit;reflexivity.
 - destruct n;apply edge;reflexivity.
 - destruct n;apply edge;reflexivity.
 - destruct n;apply edge;reflexivity.
 - destruct xs,n;apply edge;reflexivity.
 - destruct xs,n;apply edge;reflexivity.
Qed.
Theorem port_run {A:Set} q d w b (o:term symbol A):finishes act join (Job q)d w b ->
 RAMPortTrace.path positive table (drawing(Job q)o)d w(drawing(Returned b)o).
Proof. apply RadixReplyTraversal.port_trace.
 - intros;apply entered.
 - intros ? [] x;reflexivity.
 - intros ? [] l r;reflexivity.
Qed.
Lemma word_sort {A:Set} bs:material (@word bs)=rename Sort (@RadixPorts.bits A bs).
Proof. induction bs;cbn;congruence. Qed.
Lemma bank_sort {A:Set} t:material(rows t)=rename Sort (@RadixPorts.tree A (expand(values t))).
Proof. induction t as [[b l][c r] s|l L r R];cbn [values expand rows row RadixScatter.idle RadixPorts.tree
 RadixPorts.fork_term material rename map];rewrite ?word_sort,?L,?R;reflexivity. Qed.
Lemma packed_sort {A:Set} t:material(packed t)=rename Sort (@RadixPorts.tree A t).
Proof. induction t as [[k x]|l L r R];cbn [packed RadixPorts.tree RadixPorts.fork_term material rename map];rewrite ?word_sort,?L,?R;reflexivity. Qed.
Definition pair_start {A:Set} w t (o:term symbol A):=equation
 (rename Sort (RadixPorts.tree(expand(values t))))
 (bus Begin[material(directory(sites t));bus ToRank[rename Sort(RadixPorts.counter w);o]]).
Theorem prepare_rank {A:Set} f t(o:term symbol A):fixed f t ->
 exists d w, RAMPortTrace.path positive table (pair_start (2*f)t o) d w
   (RadixScatter.scatter_start Sort (2*f)(Some(output t))o) /\
 d<=4*height(values t)+13+4*f /\ w+3<=(16+4*f)*leaves(values t).
Proof.
 intro Uniform;destruct(execute Uniform)as [d [w [Go [D W]]]].
 set (cont:=bus ToRank[rename Sort (RadixPorts.counter (2*f));o]).
 pose proof (port_run cont Go)as P.
 change (RAMPortTrace.path positive table (equation(material(rows t))
  (bus Begin[material(directory(sites t));cont]))d w
  (done_(material(packed(output t)))cont)) in P.
 rewrite bank_sort,packed_sort in P. exists(d+1),(w+1);split;[|lia].
 eapply RAMPortTrace.link;[exact P|].
 change(RAMPortTrace.path positive table (done_(rename Sort(RadixPorts.tree(output t)))cont) 1 (1+0)
     (RadixScatter.scatter_start Sort (2*f)(Some(output t))o)).
 eapply RAMPortTrace.step;[|constructor];eapply sweep;[constructor|exact I|apply interact;reflexivity|constructor].
Qed.
Print Assumptions signature.
Print Assumptions prepare_rank.

Unset Universe Polymorphism.

Definition record:=(child*child*bytes)%type.
Definition pair_data (e:record):=(data(fst(fst e)),data(snd(fst e))).
Definition width_ok f (e:record):=length(snd(fst(fst e)))=f /\ length(snd(snd(fst e)))=f.
Fixpoint locate {A} h start (xs:list A) k :option A:=match xs with
 | []=>None|x::tl=>if eqbits (NetVector.digits h start) k then Some x else locate h (S start) tl k end.
Definition indexed {A} h (xs:list A):=trie h (fun k=>option_map Leaf(locate h 0 xs k)) [].
Fixpoint assemble (t:rope record):layout:=match t with
 | Leaf ((x,y),s)=>Cell x y s | Fork l r=>Cat(assemble l)(assemble r) end.
Lemma locate_numbered h es : forall i k,
 find_pair k (numbered h i (map pair_data es))=option_map pair_data (locate h i es k).
Proof. induction es as [|e es IH];intros;[reflexivity|];cbn [map numbered find_pair locate];
 destruct(eqbits _ _);[reflexivity|apply IH]. Qed.
Lemma locate_map {A B} h(f:A->B)xs : forall i k,
 locate h i (map f xs) k=option_map f (locate h i xs k).
Proof. induction xs;intros;[reflexivity|];cbn [map locate];destruct(eqbits _ _);[reflexivity|apply IHxs]. Qed.
Lemma locate_in {A} h(xs:list A) : forall i k x,locate h i xs k=Some x -> In x xs.
Proof. induction xs;intros;[discriminate|];cbn [locate] in H;destruct(eqbits _ _);cbn;[left;congruence|right;eapply IHxs;exact H]. Qed.
Lemma opt_rmap_append {A B} (f:A->B) x y:
 option_map(RadixSortedRead.rmap f)(append x y)=append(option_map(RadixSortedRead.rmap f)x)(option_map(RadixSortedRead.rmap f)y).
Proof. destruct x,y;reflexivity. Qed.
Lemma opt_rmap_trie {A B} n(f:A->B)ks p:
 option_map(RadixSortedRead.rmap f)(trie n ks p)=trie n(fun k=>option_map(RadixSortedRead.rmap f)(ks k))p.
Proof. revert p;induction n;intro;[reflexivity|cbn [trie];now rewrite opt_rmap_append,!IHn]. Qed.
Lemma indexed_map {A B} h(f:A->B)xs:
 indexed h (map f xs)=option_map(RadixSortedRead.rmap f)(indexed h xs).
Proof. unfold indexed;rewrite opt_rmap_trie;apply trie_ext;intros;rewrite locate_map;destruct(locate _ _ _ _);reflexivity. Qed.
Lemma parent_rows h rs:
 parent_bank h (numbered h 0(map pair_data rs))=option_map(RadixSortedRead.rmap pair_data)(indexed h rs).
Proof. unfold parent_bank,indexed;rewrite opt_rmap_trie;apply trie_ext;intros;rewrite locate_numbered;destruct(locate _ _ _ _);reflexivity. Qed.
Lemma source_shape t:values(assemble t)=RadixSortedRead.rmap pair_data t /\ sites(assemble t)=RadixSortedRead.rmap (@snd (child*child) bytes) t.
Proof. induction t as [[[[b l][c r]] s]|l [L S] r [R T]];cbn [assemble sites values RadixSortedRead.rmap];split;rewrite ?L,?R,?S,?T;reflexivity. Qed.
Lemma trie_bound {A} n(ks:list bool->option A)p:
 opt_height(trie n(fun k=>option_map Leaf(ks k))p)<=n.
Proof. revert p;induction n;intro;[cbn [trie];destruct(ks p);reflexivity|].
 cbn [trie];eapply Nat.le_trans;[apply append_height|apply le_n_S,Nat.max_lub;apply IHn].
Qed.
Lemma trie_valid {A} n (ok:A->Prop)(ks:list bool->option A) p:
 (forall k x,ks k=Some x -> ok x) ->
 Forall ok (opt_contents(trie n(fun k=>option_map Leaf(ks k))p)).
Proof. intro H;revert p;induction n;intro;cbn [trie].
 - destruct(ks p)eqn:E;cbn;constructor;[eapply H;exact E|constructor].
 - rewrite append_contents,Forall_app;split;apply IHn.
Qed.
Lemma counted t:length(seq_of(expand(values t)))=2*leaves(values t).
Proof. induction t;[destruct l,r;cbn;lia|cbn [values expand leaves seq_of];rewrite length_app,IHt1,IHt2;lia]. Qed.
Lemma child_length xs:length(children xs)=2*length xs.
Proof. induction xs as [|[a b] xs IH];cbn;lia. Qed.
Definition saved {A:Set} h f(sites_:list bytes)(o:term symbol A):term symbol A :=
 match indexed h sites_ with
 | Some d=>bus Begin[material(directory d);bus ToRank[rename Sort(RadixPorts.counter(2*f));o]]
 | None=>o end.

(** The only additional input is a static directory of site words. Its shape
    and port term are computed solely from those words and the home width.
    Neither the answers nor a list reconstructed from them occur on this wire. *)
Theorem scatter_to_rank {A:Set} h f input (rs:list record)(o:term symbol A):
 0<length rs<=2^h -> Forall(width_ok f)rs ->
 Permutation (opt_contents input) (RadixScatter.addressed(S h)0(children(map pair_data rs))) ->
 exists u d w,indexed h rs=Some u /\
 RAMPortTrace.path positive table
   (RadixScatter.scatter_start Sort(S h)input (saved h f (map snd rs)o)) d w
   (RadixScatter.scatter_start Sort(2*f)(Some(output(assemble u)))o) /\
 d<=1+S h*(3*(opt_height input+S h)+4)+4*h+13+4*f /\
 w<=1+S h*(10*length rs+3)+(16+4*f)*length rs.
Proof.
 intros Cap Width P. set (vs:=map pair_data rs).
 assert (N:length vs=length rs) by (unfold vs;apply length_map).
 assert (K:length vs<=2^h) by lia.
 pose proof (@consecutive_siblings h input vs K P)as Shape. unfold vs in Shape;rewrite parent_rows in Shape.
 pose proof (RadixSortedRead.iter_shape (S h)input) as [Count Hgt];fold(RadixScatter.returned(S h)input)in Count.
 pose proof (@RadixScatter.addressed_count (S h)input (children vs) P) as Size;rewrite child_length in Size;unfold vs in Size;rewrite length_map in Size.
 pose proof(@trie_bound record h (locate h 0 rs) [])as H;fold(indexed h rs)in H.
 assert (Good:Forall(width_ok f)(opt_contents(indexed h rs))).
 { apply trie_valid;intros k x X;apply (proj1(Forall_forall _ _) Width);eapply locate_in;exact X. }
 pose proof (@indexed_map _ _ h (@snd (child*child)bytes) rs)as Site.
 destruct(indexed h rs)as [u|]eqn:U.
 2:{ rewrite Shape in Count;cbn in Count;exfalso;pose proof(eq_trans Count Size) as Impossible;lia. }
 pose proof (eq_trans Site (f_equal (option_map(RadixSortedRead.rmap (@snd (child*child)bytes))) U)) as Site1;clear Site;rename Site1 into Site. cbn [option_map] in Shape,Site;cbn [opt_height] in H. cbn [opt_contents] in Good.
 destruct(source_shape u)as [V Sites]. rewrite <-V in Shape;pose proof (eq_trans Site (f_equal (@Some (rope bytes)) (eq_sym Sites))) as Site1; clear Site;rename Site1 into Site.
 pose proof (@RadixScatter.scatter_run symbol Sort positive table (fun _=>eq_refl) (ltac:(intros a b;destruct a,b;reflexivity))
     A (S h) input (saved h f (map snd rs)o)) as [a [b [Run [D W]]]].
 rewrite Shape in Run;unfold RadixScatter.scatter_end,RadixPorts.bucket,RadixPorts.root in Run;
   cbn [option_map RadixPorts.get_tree] in Run.
 assert (Fields:fixed f(assemble u)).
 { unfold fixed;rewrite V,RadixSortedRead.mapped_contents,Forall_map.
   apply Forall_forall;intros [[x y]s] M;pose proof(proj1(Forall_forall _ _)Good _ M)as [L R].
   unfold pair_data,data;cbn [fst snd length] in *;lia. }
 destruct(@prepare_rank A f(assemble u)o Fields)as [e [v [Finish [E F]]]].
 unfold pair_start in Finish.
 assert (Conn:saved h f(map snd rs)o=bus Begin[material(directory(sites(assemble u)));bus ToRank[rename Sort(RadixPorts.counter(2*f));o]]).
 { unfold saved;now rewrite Site. }

 assert (Done:RAMPortTrace.path positive table
    (RadixScatter.scatter_start Sort(S h)input(saved h f(map snd rs)o))(a+e)(b+v)
    (RadixScatter.scatter_start Sort(2*f)(Some(output(assemble u)))o)).
 { eapply RAMPortTrace.link;[exact Run|];rewrite Conn;exact Finish. }
 assert(He:height(values(assemble u))=height u)by(rewrite V;apply RadixSortedRead.mapped_shape).
 assert(Kc:leaves(values(assemble u))=length rs).
 { rewrite Shape in Count;cbn [opt_leaves] in Count. pose proof (counted(assemble u))as T;rewrite seq_length in T;pose proof(eq_trans(eq_sym T)(eq_trans Count Size));lia. }
 exists u,(a+e),(b+v);split;[reflexivity|];split;[exact Done|].
 rewrite He in E;rewrite Kc in F;rewrite Size in W;split;nia.
Qed.
Print Assumptions scatter_to_rank.
