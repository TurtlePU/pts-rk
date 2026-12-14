From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactAllocation RadixCompactStores RadixRAMTreeAssets.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma word_agrees {S A:Set}(i j:RadixRAMTrie.label->S)(E:forall x,RadixRAMTrie.pos x=true->i x=j x)bs:
 rename i(@RadixRAMTrie.word A bs)=rename j(RadixRAMTrie.word bs).
Proof. induction bs;[change(node(i(RadixRAMTrie.hd NetWords.E))[]= @node S A(j(RadixRAMTrie.hd NetWords.E))[]);now rewrite E by reflexivity|];
 change(@node S A(i(RadixRAMTrie.hd(Digit a)))[rename i(RadixRAMTrie.word bs)]=node(j(RadixRAMTrie.hd(Digit a)))[rename j(RadixRAMTrie.word bs)]);now rewrite E,IHbs by reflexivity. Qed.
Lemma store_agrees {S A:Set}(i j:RadixRAMTrie.label->S)(E:forall x,RadixRAMTrie.pos x=true->i x=j x)t:
 rename i(@RadixRAMTrie.store A t)=rename j(RadixRAMTrie.store t).
Proof. assert(V:forall v,rename i(@RadixRAMTrie.payload A v)=rename j(RadixRAMTrie.payload v)).
 { intros[[tag l]r];cbn [RadixRAMTrie.payload rename map];rewrite E,!(@word_agrees S A i j E)by reflexivity;reflexivity. }
 induction t;cbn [RadixRAMTrie.store rename map];rewrite E by reflexivity;rewrite ?IHt1,?IHt2,?V;reflexivity. Qed.
Section Material.
Local Abbreviation T:=RadixOrdinaryRawHost.label.
Local Abbreviation wire:=(term T unit).
Definition sides(g:graph T unit):=match g in graph _ X return list(term T X)*list(term T X)with
 |equation(node _ xs)(node _ ys)=>(xs,ys)|_=>([],[])end.
Definition l(g:graph T unit)n:=nth n(fst(sides g))(var tt).
Definition r(g:graph T unit)n:=nth n(snd(sides g))(var tt).
Definition scraps g:=[l g 0;l g 1;r g 3;r g 4].
Definition bank k x lib t m rs rr db next:=RadixOrdinaryRawBackend.result k false x lib m rs rr(RadixRAMTreeNames.marks 0)(RadixRAMTreeNames.input_bank t)(var tt)db next.
Local Abbreviation clean:=(RadixPositiveErase.owned RadixOrdinaryRawHost.pos RadixOrdinaryRawHost.aux 10).
Lemma leaves k x lib t m rs rr db next:let g:=bank k x lib t m rs rr db next in forallb clean(scraps g)=true.
Proof. intro g;unfold scraps;cbn[forallb];rewrite !andb_true_iff;repeat split;try reflexivity.
 - set(j:=fun u=>RadixOrdinaryRawHost.before(RadixOrdinaryFinalHost.Prep(RadixOrdinarySteps.syntax u))).
   change(clean(rename RadixOrdinaryRawHost.before(rename RadixOrdinaryFinalHost.Prep(rename RadixOrdinarySteps.syntax(@RadixOperandForest.drawing unit x))))=true);rewrite !rename_twice;
   apply(@RadixStoreErase.lift _ _ _ j RadixBackendSyntax.pos RadixOrdinaryRawHost.pos RadixBackendSyntax.aux RadixOrdinaryRawHost.aux 10 _(fun _=>eq_refl)(fun _=>eq_refl)),RadixCompactAllocation.syntax_owned.
 - apply RadixRAMTreeAssets.archive.
 - apply RadixRAMTreeAssets.left_own,RadixRAMTreeAssets.base_num. Qed.
Lemma projected_sum a b (s h t m u v d n o:wire):
 let g:=equation(node a[s;h;t])(node b[m;u;v;d;n;o])in
 fold_right Nat.add 0(map agents(scraps g))<=size g.
Proof. cbn[scraps l r sides fst snd nth map size agents fold_right];lia. Qed.
Lemma field_sum k x lib t m rs rr db next:let g:=bank k x lib t m rs rr db next in fold_right Nat.add 0(map agents(scraps g))<=size g.
Proof. apply projected_sum. Qed.
End Material.
Print Assumptions leaves.
