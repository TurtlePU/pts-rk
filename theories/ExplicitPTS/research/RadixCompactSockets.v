From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactListRules RadixCompactListHost RadixCompactDomain RadixPoolPad RadixPoolEmit RadixRAMTreeLoop RadixRAMDispatch RadixRAMRankAnswer RadixRAMRequests.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive engine:Set:=Tree(x:RadixRAMTreeLoop.label)|Domain(x:RadixCompactDomain.label)|Pad(x:RadixPoolPad.label).
Definition work w:=match w with RadixCompactListRules.Sort=>RadixRAMRequests.JSort|RadixCompactListRules.Inline=>RadixRAMRequests.JInline|RadixCompactListRules.Virtual=>RadixRAMRequests.JVirtual|RadixCompactListRules.Equal=>RadixRAMRequests.JEq|RadixCompactListRules.Paths=>RadixRAMRequests.JPaths end.
Definition work_at w:=match w with RadixRAMRequests.JSort=>RadixCompactListRules.Job RadixCompactListRules.Sort|RadixRAMRequests.JInline=>RadixCompactListRules.Job RadixCompactListRules.Inline|RadixRAMRequests.JVirtual=>RadixCompactListRules.Job RadixCompactListRules.Virtual|RadixRAMRequests.JEq=>RadixCompactListRules.Job RadixCompactListRules.Equal|RadixRAMRequests.JPaths=>RadixCompactListRules.Job RadixCompactListRules.Paths|RadixRAMRequests.JShared=>RadixCompactListRules.SharedJob end.
Definition kind k:=match k with RadixCompactListRules.Absent=>RadixRAMSource.Absent|RadixCompactListRules.ZeroRank=>RadixRAMSource.ZeroRank|RadixCompactListRules.Component=>RadixRAMSource.Component|RadixCompactListRules.Local=>RadixRAMSource.Local|RadixCompactListRules.Global=>RadixRAMSource.Global|RadixCompactListRules.Product=>RadixRAMSource.Product|RadixCompactListRules.Applied=>RadixRAMSource.Applied|RadixCompactListRules.Erased=>RadixRAMSource.Erased end.
Definition kind_at k:=match k with RadixRAMSource.Absent=>RadixCompactListRules.Absent|RadixRAMSource.ZeroRank=>RadixCompactListRules.ZeroRank|RadixRAMSource.Component=>RadixCompactListRules.Component|RadixRAMSource.Local=>RadixCompactListRules.Local|RadixRAMSource.Global=>RadixCompactListRules.Global|RadixRAMSource.Product=>RadixCompactListRules.Product|RadixRAMSource.Applied=>RadixCompactListRules.Applied|RadixRAMSource.Erased=>RadixCompactListRules.Erased end.
Definition route x:=match x with
 |RadixCompactListRules.Collected=>Tree(RadixRAMTreeLoop.job(RadixRAMRequests.New RadixRAMRequests.Collected))|RadixCompactListRules.Archive=>Tree(RadixRAMTreeLoop.job(RadixRAMRequests.New(RadixRAMRequests.Archive false)))|RadixCompactListRules.Job k=>Tree(RadixRAMTreeLoop.job(RadixRAMRequests.New(RadixRAMRequests.Job(work k))))|RadixCompactListRules.SharedJob=>Tree(RadixRAMTreeLoop.job(RadixRAMRequests.New(RadixRAMRequests.Job RadixRAMRequests.JShared)))|RadixCompactListRules.Nil=>Tree(RadixRAMTreeLoop.job(RadixRAMRequests.New RadixRAMRequests.Nil))|RadixCompactListRules.ScalarLoop b=>Tree(RadixRAMTreeLoop.New(RadixRAMTreeLoop.Loop b))
 |RadixCompactListRules.DeclCalc=>Domain(RadixCompactDomain.K(RadixRAMStatements.alu(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus true Eq)))|RadixCompactListRules.DeclSelect=>Domain(RadixCompactDomain.K(RadixRAMStatements.New RadixRAMStatements.Select))|RadixCompactListRules.DomainTake=>Domain(RadixCompactDomain.C RadixCompactDomain.Take)|RadixCompactListRules.DomainPresent=>Domain(RadixCompactDomain.C RadixCompactDomain.Valid)|RadixCompactListRules.DomainAbsent=>Domain(RadixCompactDomain.C RadixCompactDomain.Invalid)|RadixCompactListRules.Drop=>Domain(RadixCompactDomain.C RadixCompactDomain.Clear)
 |RadixCompactListRules.Copy=>Tree(RadixRAMTreeLoop.Old(RadixRAMDispatch.bnd(RadixRAMBindings.row RadixRAMTrie.Rows.Copy)))|RadixCompactListRules.ReadSource=>Tree(RadixRAMTreeLoop.Old(RadixRAMDispatch.New RadixRAMDispatch.Save))|RadixCompactListRules.Raw=>Tree(RadixRAMTreeLoop.Old(RadixRAMDispatch.New RadixRAMDispatch.Raw))|RadixCompactListRules.ScalarCase=>Tree(RadixRAMTreeLoop.New RadixRAMTreeLoop.Case)|RadixCompactListRules.Borrow k=>Tree(RadixRAMTreeLoop.Old(RadixRAMDispatch.New(RadixRAMDispatch.Borrow(kind k))))|RadixCompactListRules.ScalarResult b=>Tree(RadixRAMTreeLoop.ans(RadixRAMRankAnswer.New(RadixRAMRankAnswer.Result b)))|RadixCompactListRules.One b=>Tree(RadixRAMTreeLoop.New(RadixRAMTreeLoop.One b))
 |RadixCompactListRules.Pad=>Pad(RadixPoolPad.C RadixPoolPad.Pad)|RadixCompactListRules.PadLeft=>Pad(RadixPoolPad.C RadixPoolPad.Left)|RadixCompactListRules.Issued=>Pad(RadixPoolPad.K(RadixPoolEmit.C RadixPoolEmit.Complete))|RadixCompactListRules.Guard b=>Pad(RadixPoolPad.K(RadixPoolEmit.I(RadixPoolEmit.Guard b)))end.
Definition treetag t:=match t with
 |RadixRAMTreeLoop.New(RadixRAMTreeLoop.Loop b)=>Some(RadixCompactListRules.ScalarLoop b)|RadixRAMTreeLoop.New(RadixRAMTreeLoop.One b)=>Some(RadixCompactListRules.One b)
 |RadixRAMTreeLoop.Old(RadixRAMDispatch.New RadixRAMDispatch.Raw)=>Some RadixCompactListRules.Raw|RadixRAMTreeLoop.Old(RadixRAMDispatch.New(RadixRAMDispatch.Borrow k))=>Some(RadixCompactListRules.Borrow(kind_at k))
 |RadixRAMTreeLoop.Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.New(RadixRAMRankAnswer.Result b)))=>Some(RadixCompactListRules.ScalarResult b)
 |RadixRAMTreeLoop.Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.New RadixRAMRequests.Collected)))=>Some RadixCompactListRules.Collected|RadixRAMTreeLoop.Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.New(RadixRAMRequests.Archive false))))=>Some RadixCompactListRules.Archive
 |RadixRAMTreeLoop.Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.New RadixRAMRequests.Nil)))=>Some RadixCompactListRules.Nil|RadixRAMTreeLoop.Old(RadixRAMDispatch.Old(RadixRAMRankAnswer.Old(RadixRAMRequests.New(RadixRAMRequests.Job k))))=>Some(work_at k)
 |_=>None end.
Definition domtag t:=match t with RadixCompactDomain.C RadixCompactDomain.Valid=>Some RadixCompactListRules.DomainPresent|RadixCompactDomain.C RadixCompactDomain.Invalid=>Some RadixCompactListRules.DomainAbsent|_=>None end.
Definition padtag t:=match t with RadixPoolPad.K(RadixPoolEmit.C RadixPoolEmit.Complete)=>Some RadixCompactListRules.Issued|_=>None end.
Definition visible e:=match e with Tree t=>treetag t|Domain t=>domtag t|Pad t=>padtag t end.
Lemma reflection x:RadixCompactListHost.observed x=true->visible(route x)=Some x.
Proof. destruct x;cbn [RadixCompactListHost.observed];try discriminate;try reflexivity;destruct k;reflexivity. Qed.
Lemma inversion e k:visible e=Some k->route k=e.
Proof. destruct e as[t|t|t];cbn[visible];unfold treetag,domtag,padtag;intro E;
 repeat match type of E with context[match ?y with _=>_ end]=>is_var y;destruct y;try discriminate end;
 injection E as <-;try reflexivity;repeat match goal with h:RadixRAMRequests.guard|-_=>destruct h|h:RadixRAMSource.descriptor|-_=>destruct h end;reflexivity. Qed.
Definition polarity e:=match e with Tree t=>RadixRAMTreeLoop.pos t|Domain t=>RadixCompactDomain.pos t|Pad t=>RadixPoolPad.pos t end.
Definition arity e:=match e with Tree t=>RadixRAMTreeLoop.aux t|Domain t=>RadixCompactDomain.aux t|Pad t=>RadixPoolPad.aux t end.
Lemma polarity_exact x:polarity(route x)=RadixCompactListRules.sign x.
Proof. destruct x;try reflexivity;destruct k;reflexivity. Qed.
Lemma arity_exact x:arity(route x)=RadixCompactListRules.degree x.
Proof. destruct x;try reflexivity;destruct k;reflexivity. Qed.
Print Assumptions reflection.
