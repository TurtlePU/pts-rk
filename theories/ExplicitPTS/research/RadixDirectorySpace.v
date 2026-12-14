From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortInjection.
From PTSrk.ExplicitPTS.research Require RadixChoicePresence RadixRAMTrie.
Import ListNotations.
Set Implicit Arguments.
(** Count only the agents in the two returned lookup tries. Sharing their
    continuation with a large compiled program does not enter this bound. *)
Definition size_ t:=agents(@RadixRAMTrie.store unit t).
Lemma word {A:Set}bs:agents(@RadixRAMTrie.word A bs)=S(length bs).
Proof. induction bs;[reflexivity|change(S(agents(@RadixRAMTrie.word A bs)+0)=S(S(length bs)));rewrite IHbs;lia]. Qed.
Lemma leaf f j n:size_(RadixRAMTrie.Leaf(RadixChoiceIndex.cell f j n))=2*f+4.
Proof. unfold size_,RadixChoiceIndex.cell;cbn[RadixRAMTrie.store RadixRAMTrie.payload agents map fold_right];rewrite !word,!digits_length;lia. Qed.
Lemma fork l r:size_(RadixRAMTrie.Fork l r)=1+size_ l+size_ r.
Proof. unfold size_;cbn[RadixRAMTrie.store agents map fold_right];lia. Qed.
Lemma positive t:1<=size_ t. Proof. destruct t;unfold size_;cbn[RadixRAMTrie.store agents map fold_right];lia. Qed.
Lemma write f j n k t:size_(RadixRAMTrie.write k(RadixChoiceIndex.cell f j n)t)<=size_ t+2*length k+2*f+3.
Proof. revert t;induction k as[|b k IH];intro t;[cbn[RadixRAMTrie.write length];rewrite leaf;pose proof(positive t);lia|].
 destruct t as[|v|l r];destruct b;cbn[RadixRAMTrie.write length];rewrite fork;try rewrite (fork l r);
 first[pose proof(IH RadixRAMTrie.Empty);change(size_ RadixRAMTrie.Empty)with 1 in *;try pose proof(positive(RadixRAMTrie.Leaf v));lia|pose proof(IH l);lia|pose proof(IH r);lia]. Qed.
Definition mass db:=size_(fst db)+size_(snd db).
Lemma update f i j db row:RadixChoiceIndex.width f row->mass(RadixChoiceIndex.update f i j db row)<=mass db+6*f+3.
Proof. destruct row as[[key|]n],db as[l r];unfold RadixChoiceIndex.width,mass;cbn[fst snd RadixChoiceIndex.update];intro W.
 - pose proof(@write f j n(RadixChoiceIndex.groupkey f i key)r)as P;rewrite RadixChoiceIndex.group_length in P by exact W;lia.
 - pose proof(@write f j n(RadixChoiceIndex.basekey f i)l)as P;unfold RadixChoiceIndex.basekey in *;rewrite digits_length in P;lia. Qed.
Lemma add f i rows:Forall(RadixChoiceIndex.width f)rows->forall j db,mass(RadixChoiceBuild.add_rows f i j db rows)<=mass db+(6*f+3)*length rows.
Proof. induction 1;intros j db;[cbn;lia|cbn[RadixChoiceBuild.add_rows length];pose proof(@update f i j db x H);specialize(IHForall(S j)(RadixChoiceIndex.update f i j db x));nia]. Qed.
Lemma index f xs:Forall(RadixChoiceBuild.width_ok f)xs->forall i j db,mass(RadixChoiceBuild.index f i j db xs)<=mass db+(6*f+3)*RadixChoiceBuild.mass xs.
Proof. induction 1 as[|[[p e]rows]xs W Tail IH];intros i j db;[cbn;lia|];cbn[RadixChoiceBuild.index];
 specialize(IH(S i)(j+length rows)(RadixChoiceBuild.add_rows f i j db rows));pose proof(@add f i rows W j db);
 change(RadixChoiceBuild.mass(((p,e),rows)::xs))with(length rows+RadixChoiceBuild.mass xs);nia. Qed.
Theorem stored f xs:Forall(RadixChoiceBuild.width_ok f)xs->mass(RadixChoicePresence.db f xs)<=2+(6*f+3)*RadixChoiceBuild.mass xs.
Proof. intro W;apply(@index f xs W 0 0 RadixChoicePresence.empty). Qed.
Print Assumptions stored.
