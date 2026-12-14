From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixReplyTraversal RadixReplyValues.
Import ListNotations.
Set Implicit Arguments.

(** Each home holds a presence bit followed by its fixed-width value.
    A missing root name has value zero, as specified by [read_name]. *)
Definition digits2:=(list(bool*bool)).
Record comparison:Set:=Cmp {left_header:bool;right_header:bool;fields:digits2}.
Definition words e:bytes*bytes:=(left_header e::map fst(fields e),right_header e::map snd(fields e)).
Definition eqfields(xs:digits2):=forallb(fun p=>Bool.eqb(fst p)(snd p))xs.
Definition equal e:=eqfields(fields e).
Definition join(_:unit):=andb.
Fixpoint all(t:rope comparison):bool:=match t with Leaf e=>equal e|Fork l r=>all l&&all r end.
Lemma all_rows t:all t=forallb equal(seq_of t).
Proof. induction t;[cbn;apply eq_sym;apply andb_true_r|cbn;now rewrite forallb_app,IHt1,IHt2]. Qed.
Definition encode (x y:bytes):=Cmp(hd false x)(hd false y)(combine(tl x)(tl y)).
Lemma split_digits (x y:bytes):length x=length y->map fst(combine x y)=x /\ map snd(combine x y)=y.
Proof. revert y;induction x as [|a x IH];intros [|b y] E;try discriminate;[auto|];injection E as E;destruct(IH _ E);cbn;split;congruence. Qed.
Lemma words_encode a b x y:length x=length y->words(encode(a::x)(b::y))=(a::x,b::y).
Proof. intro W;unfold encode,words;cbn [hd tl left_header right_header fields];now destruct(split_digits x y W)as [-> ->]. Qed.
Lemma eq_digits (x y:bytes):length x=length y->eqfields(combine x y)=same_bits x y.
Proof. revert y;induction x as [|a x IH];intros [|b y] E;try discriminate;[reflexivity|];injection E as E;cbn [eqfields combine forallb same_bits fst snd];f_equal;apply IH,E. Qed.

Inductive request:Set:=
 |Check(t:rope comparison)|Inspect(t:rope comparison)|LeftEnd(e:comparison)|RightRow(e:comparison)
 |RightEnd(e:comparison)|HeaderL(e:comparison)|HeaderR(e:comparison)
 |Compare(acc:bool)(xs:digits2)|Other(acc a b:bool)(xs:digits2)|Stop(acc:bool).
Definition act(q:request):action request unit bool:=match q with
 |Check t=>Again(Inspect t)
 |Inspect(Leaf e)=>Again(LeftEnd e)|Inspect(Fork l r)=>ForkJobs tt(Check l)(Check r)
 |LeftEnd e=>Again(RightRow e)|RightRow e=>Again(RightEnd e)|RightEnd e=>Again(HeaderL e)
 |HeaderL e=>Again(HeaderR e)|HeaderR e=>Again(Compare true(fields e))
 |Compare c ((a,b)::tl)=>Again(Other c a b tl)|Compare c []=>Again(Stop c)
 |Other c a b xs=>Again(Compare(c&&Bool.eqb a b)xs)|Stop c=>Emit c end.
Lemma compare_exec xs:forall c,finishes act join(Job(Compare c xs))(2*length xs+2)(2*length xs+2)(c&&eqfields xs).
Proof. induction xs as [|[a b] xs IH];intro c.
 - cbn [length eqfields forallb];rewrite andb_true_r;eapply again_run;[reflexivity|apply emit_run;reflexivity].
 - replace (2*length((a,b)::xs)+2)with(1+(1+(2*length xs+2))) by(cbn;lia).
   cbn [eqfields forallb fst snd];rewrite andb_assoc;eapply again_run;[reflexivity|];eapply again_run;[reflexivity|apply IH].
Qed.
Definition row_width n e:=length(fields e)<=n.
Theorem execute t n:Forall(row_width n)(seq_of t)->
 exists d w,finishes act join(Job(Check t))d w(all t) /\ d<=4*height t+2*n+9 /\ w+4<=(2*n+13)*leaves t.
Proof. induction t as [e|l L r R];intro W.
 - pose proof(Forall_inv W)as Sz;unfold row_width in Sz. pose proof (compare_exec(fields e)true)as C.
   exists(7+(2*length(fields e)+2)),(7+(2*length(fields e)+2));split.
   + do 7(eapply again_run;[reflexivity|]);exact C.
   + cbn [height leaves];split;lia.
 - apply Forall_app in W as [WL WR];destruct(L WL)as [a [b [X [A B]]]],(R WR)as [e [k [Y [E F]]]].
   destruct(@fork_run _ _ _ act join (Inspect(Fork l r)) _ _ _ _ _ _ _ _ _ eq_refl X Y)as [j [P T]].
   eexists;eexists;split;[eapply again_run;[reflexivity|exact P]|].
   cbn [height leaves];rewrite Nat.mul_add_distr_l;split;lia.
Qed.
Print Assumptions execute.
