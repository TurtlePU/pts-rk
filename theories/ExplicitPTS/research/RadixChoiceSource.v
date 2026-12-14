From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixChoicePorts RadixChoiceWords RadixChoiceIndex RadixChoiceBuild RadixForestCatalog RadixBundleRun.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Notation D:=RadixChoicePorts.data.
Definition forest(d:D):RadixForestPorts.label:=match d with
 |RadixChoicePorts.Empty=>RadixForestPorts.C RadixForestPorts.Empty
 |RadixChoicePorts.Owner=>RadixForestPorts.C RadixForestPorts.Dir
 |RadixChoicePorts.Line=>RadixForestPorts.Bundle(RadixBundleHost.C RadixBundleHost.Directory)
 |RadixChoicePorts.Stop=>RadixForestPorts.Bundle(RadixBundleHost.Groups(RadixGroupCollect.C RadixGroupCollect.Stop))
 |RadixChoicePorts.Default=>RadixForestPorts.Bundle(RadixBundleHost.C RadixBundleHost.NoKey)
 |RadixChoicePorts.Key=>RadixForestPorts.Bundle(RadixBundleHost.C RadixBundleHost.Key)
 |RadixChoicePorts.End RadixChoicePorts.Field=>RadixForestPorts.Bundle(RadixBundleHost.Pieces(RadixViewPieces.K(RadixViewArithmetic.K RadixPorts.EndKey)))
 |RadixChoicePorts.Bit RadixChoicePorts.Field b=>RadixForestPorts.Bundle(RadixBundleHost.Pieces(RadixViewPieces.K(RadixViewArithmetic.K(RadixPorts.Digit b))))
 |RadixChoicePorts.End RadixChoicePorts.KeyWord=>RadixForestPorts.Bundle(RadixBundleHost.Groups(RadixGroupCollect.K RadixMoveTrie.End))
 |RadixChoicePorts.Bit RadixChoicePorts.KeyWord b=>RadixForestPorts.Bundle(RadixBundleHost.Groups(RadixGroupCollect.K(RadixMoveTrie.Bit b)))end.
Definition decode s:=match s with
 |RadixForestPorts.C RadixForestPorts.Empty=>Some RadixChoicePorts.Empty
 |RadixForestPorts.C RadixForestPorts.Dir=>Some RadixChoicePorts.Owner
 |RadixForestPorts.Bundle(RadixBundleHost.C RadixBundleHost.Directory)=>Some RadixChoicePorts.Line
 |RadixForestPorts.Bundle(RadixBundleHost.C RadixBundleHost.NoKey)=>Some RadixChoicePorts.Default
 |RadixForestPorts.Bundle(RadixBundleHost.C RadixBundleHost.Key)=>Some RadixChoicePorts.Key
 |RadixForestPorts.Bundle(RadixBundleHost.Groups(RadixGroupCollect.C RadixGroupCollect.Stop))=>Some RadixChoicePorts.Stop
 |RadixForestPorts.Bundle(RadixBundleHost.Pieces(RadixViewPieces.K(RadixViewArithmetic.K RadixPorts.EndKey)))=>Some(RadixChoicePorts.End RadixChoicePorts.Field)
 |RadixForestPorts.Bundle(RadixBundleHost.Pieces(RadixViewPieces.K(RadixViewArithmetic.K(RadixPorts.Digit b))))=>Some(RadixChoicePorts.Bit RadixChoicePorts.Field b)
 |RadixForestPorts.Bundle(RadixBundleHost.Groups(RadixGroupCollect.K RadixMoveTrie.End))=>Some(RadixChoicePorts.End RadixChoicePorts.KeyWord)
 |RadixForestPorts.Bundle(RadixBundleHost.Groups(RadixGroupCollect.K(RadixMoveTrie.Bit b)))=>Some(RadixChoicePorts.Bit RadixChoicePorts.KeyWord b)
 | _=>None end.
Lemma reflected d:decode(forest d)=Some d.
Proof. destruct d;try destruct k;reflexivity. Qed.
Lemma exact_label s d:decode s=Some d->forest d=s.
Proof. unfold decode;repeat match goal with |-context[match ?s with _=>_ end]=>destruct s end;try discriminate;intros E;now injection E as <-. Qed.
Lemma polar d:RadixForestPorts.pos(forest d)=true. Proof. destruct d;try destruct k;reflexivity. Qed.
Lemma arity d:RadixForestPorts.aux(forest d)=RadixChoicePorts.aux(RadixChoicePorts.Raw d). Proof. destruct d;try destruct k;reflexivity. Qed.

Definition records f rs pin(ts:list(ClosedTarget.tree*nat)):list RadixChoiceBuild.bundle:=
 map(fun z=>let '(t,p):=z in (p,p+ClosedTarget.size t,RadixForestRun.directory_contents f rs t p pin))ts.
Section Shared.
Context {T A:Set}(j:RadixForestPorts.label->T)(i:RadixChoicePorts.label->T)
(aligned:forall d,j(forest d)=i(RadixChoicePorts.Raw d)).
Lemma bits k bs:
 rename j(match k with RadixChoicePorts.Field=>rename RadixForestPorts.Bundle(@RadixBundleRun.word A bs)
 |RadixChoicePorts.KeyWord=>@RadixForestRun.itemword A bs end)=rename i(@RadixChoiceWords.rawword A k bs).
Proof. induction bs as[|a bs IH];[destruct k;cbn;rewrite <-aligned;reflexivity|].
 destruct k.
 - change(node(j(forest(RadixChoicePorts.Bit RadixChoicePorts.Field a)))[rename j(rename RadixForestPorts.Bundle(@RadixBundleRun.word A bs))]=
   node(i(RadixChoicePorts.Raw(RadixChoicePorts.Bit RadixChoicePorts.Field a)))[rename i(@RadixChoiceWords.rawword A RadixChoicePorts.Field bs)]);now rewrite aligned,IH.
 - change(node(j(forest(RadixChoicePorts.Bit RadixChoicePorts.KeyWord a)))[rename j(@RadixForestRun.itemword A bs)]=
   node(i(RadixChoicePorts.Raw(RadixChoicePorts.Bit RadixChoicePorts.KeyWord a)))[rename i(@RadixChoiceWords.rawword A RadixChoicePorts.KeyWord bs)]);now rewrite aligned,IH. Qed.
Lemma field f n:rename j(@RadixForestRun.field A f n)=rename i(@RadixChoiceWords.field A f n).
Proof. exact(bits RadixChoicePorts.Field(digits f n)). Qed.
Lemma rows f xs:rename j(@RadixForestRun.directory A f xs)=rename i(@RadixChoiceIndex.rows A f xs).
Proof. induction xs as[|[k n]xs IH];[change(@node T A(j(forest RadixChoicePorts.Stop))[]=node(i(RadixChoicePorts.Raw RadixChoicePorts.Stop))[]);now rewrite aligned|].
 change(node(j(forest RadixChoicePorts.Line))[rename j(rename RadixForestPorts.Bundle(@RadixBundleRun.key A k));rename j(@RadixForestRun.field A f n);rename j(@RadixForestRun.directory A f xs)]=
 node(i(RadixChoicePorts.Raw RadixChoicePorts.Line))[rename i(@RadixChoiceIndex.key A k);rename i(@RadixChoiceWords.field A f n);rename i(@RadixChoiceIndex.rows A f xs)]).
 rewrite aligned,IH,field;destruct k as[bs|];cbn[RadixChoiceIndex.key RadixChoicePorts.r rename map];
 [change(rename j(rename RadixForestPorts.Bundle(@RadixBundleRun.key A(Some bs))))with(node(j(forest RadixChoicePorts.Key))[rename j(@RadixForestRun.itemword A bs)]);
 rewrite aligned,(bits RadixChoicePorts.KeyWord bs)|change(rename j(rename RadixForestPorts.Bundle(@RadixBundleRun.key A None)))with(@node T A(j(forest RadixChoicePorts.Default))[]);rewrite aligned];reflexivity. Qed.
Theorem directory f rs pin xs:
 rename j(RadixForestCatalog.dirs f rs pin xs(RadixForestPorts.c RadixForestPorts.Empty[]))=
 rename i(@RadixChoiceBuild.owners A f(records f rs pin xs)).
Proof. induction xs as[|[t p]xs IH];[change(@node T A(j(forest RadixChoicePorts.Empty))[]=node(i(RadixChoicePorts.Raw RadixChoicePorts.Empty))[]);now rewrite aligned|].
 lazymatch goal with |- _ = ?rhs =>change(node(j(forest RadixChoicePorts.Owner))[rename j(@RadixForestRun.field A f p);rename j(@RadixForestRun.field A f(p+ClosedTarget.size t));
 rename j(@RadixForestRun.directory A f(RadixForestRun.directory_contents f rs t p pin));rename j(RadixForestCatalog.dirs f rs pin xs(RadixForestPorts.c RadixForestPorts.Empty[]))]=rhs)end.
 rewrite aligned,IH,rows,!field;reflexivity. Qed.
End Shared.
Print Assumptions directory.
