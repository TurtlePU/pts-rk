From Stdlib Require Import Arith.PeanoNat List Bool.
From PTSrk.ExplicitPTS Require Import PRAMPortDispatch PRAMCodeTag PRAMCompileAlphabet RAMPortGraph RAMPortInjection.
Import ListNotations.
Set Universe Polymorphism.
Definition symbols:=map compiler PRAMPortDispatch.finite_names++map Tag PRAMCodeTag.labels.
Lemma hand p:In p PRAMPortDispatch.finite_names->In(compiler p)symbols.
Proof. intro I;apply in_or_app;left;apply in_map,I. Qed.
Lemma tag p:In p PRAMCodeTag.labels->In(Tag p)symbols.
Proof. intro I;apply in_or_app;right;apply in_map,I. Qed.
Lemma tag_support p n g:PRAMCodeTag.table p n=Some g->In p PRAMCodeTag.labels /\ In n PRAMCodeTag.labels.
Proof. unfold PRAMCodeTag.table;destruct(within p && within n)eqn:K;try discriminate;intros _;apply andb_true_iff in K as [P N];split;apply listed;assumption. Qed.
Local Opaque symbols PRAMPortDispatch.finite_names PRAMCodeTag.labels.
Theorem used p n g:PRAMCompileAlphabet.table p n=Some g->In p symbols /\In n symbols.
Proof. destruct n as [h| |k q].
 - destruct p as [x| | ];[|discriminate|discriminate];rewrite tag_rule;destruct(PRAMCodeTag.table x h)eqn:U;[intros _|discriminate];destruct(tag_support _ _ _ U);split;apply tag;assumption.
 - discriminate.
 - unfold PRAMCompileAlphabet.table;destruct(source p)as [s|]eqn:P;[|discriminate];destruct(PRAMPortDispatch.table s(PRAMPortDispatch.Desk k q))as [v|]eqn:R;try discriminate;intros _;
   destruct(installed_pair _ _ _ R)as [A B];rewrite(source_in _ _ P);split;[exact(hand _ A)|exact(hand _ B)]. Qed.
