(** A polynomial pairing for arithmetic trace fields. It is an auxiliary
    encoding only; the input proof number still uses ProofBinaryCodec. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax.
Module ArithmeticTreeCodes.
Definition pair x y:=32+(x+y)*(x+y)+x.
Theorem pair_injective x y u v:pair x y=pair u v->x=u /\ y=v.
Proof.
 unfold pair;intro E.
 assert(H:x+y=u+v).
 { destruct(Nat.lt_trichotomy(x+y)(u+v))as[H|[H|H]];try assumption;
   assert(0<=x*y)by lia;assert(0<=u*v)by lia;nia. }
 split;nia.
Qed.
Lemma pair_bounds x y:x<pair x y /\ y<pair x y /\ 32<=pair x y.
Proof. unfold pair;split;[nia|];split;nia. Qed.
Definition tag_number t:=match t with
 |NZero=>0|POne=>1|PEven=>2|POdd=>3|TSort=>4|TVar=>5|TPi=>6|TLam=>7|TApp=>8
 |SContract=>9|SPiLeft=>10|SPiRight=>11|SLamLeft=>12|SLamRight=>13|SAppLeft=>14|SAppRight=>15
 |ERefl=>16|EReduce=>17|ESym=>18|ETrans=>19|CSort=>20|CVar=>21|CProduct=>22|CAbstraction=>23
 |CApplication=>24|CConversion=>25|GEmpty=>26|GExtend=>27|Input=>28 end.
Lemma tag_bound t:tag_number t<32.
Proof. destruct t;cbn [tag_number];lia. Qed.
Lemma tag_injective t u:tag_number t=tag_number u->t=u.
Proof. destruct t,u;cbn [tag_number];intros;congruence. Qed.
Fixpoint encode c:=match c with Atom t=>tag_number t|Pair a b=>pair(encode a)(encode b)end.
Theorem encode_injective c:forall d,encode c=encode d->c=d.
Proof.
 induction c as[t|a IHa b IHb];intros[u|x y]E;cbn [encode] in E.
 - f_equal;apply tag_injective,E.
 - pose proof(tag_bound t);pose proof(pair_bounds(encode x)(encode y));lia.
 - pose proof(tag_bound u);pose proof(pair_bounds(encode a)(encode b));lia.
 - apply pair_injective in E as[EA EB];f_equal;auto.
Qed.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Fixpoint numeral n:=match n with 0=>Zero|S n=>Succ(numeral n)end.
Definition pair_term x y:=Add(Add(numeral 32)(Mul(Add x y)(Add x y)))x.
Lemma numeral_value n v:term_value v(numeral n)=n.
Proof. induction n;cbn [numeral term_value];congruence. Qed.
Lemma pair_value x y v:term_value v(pair_term x y)=pair(term_value v x)(term_value v y).
Proof. unfold pair_term,pair;cbn [term_value];rewrite numeral_value;reflexivity. Qed.
End ArithmeticTreeCodes.
Print Assumptions ArithmeticTreeCodes.encode_injective.
