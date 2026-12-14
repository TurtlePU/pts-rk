From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetExchange NetControl.
From PTSrk.ExplicitPTS Require PRAMProgram.
Import ListNotations.

Definition post_slots (k:post):list tree := match k with
 |Build _|StartMerge _|MergeChildren _|InitialValue|AfterPropagation|Ordered|BankCopies|SortReplies|StartGather|StripKeys|AddFlag _|Canonical|StripZeros|AddCounts=>[]
 |Divide l r|TagChildren _ l r|BroadcastBoth l r|UnwrapBoth l r|EnumerateBoth l r=>[l;r]
 |Restore x=>[x]
 |Rejoin l=>[l]
 |Keep t=>[t]
 |Marked orig|Propagated orig=>[orig]
 |StoreValue value=>[value]
 |MulCopies rest acc=>[rest;acc]
 |MulNext rest shifted=>[rest;shifted]
 |ContinueTest _ tail=>[tail]
 |Fetched default=>[default]
 end.
Definition post_map (f:tree->tree) (k:post):post := match k with
 |Build frame=>Build frame
 |StartMerge dir=>StartMerge dir
 |MergeChildren dir=>MergeChildren dir
 |InitialValue=>InitialValue
 |AfterPropagation=>AfterPropagation
 |Divide l r=>Divide (f l) (f r)
 |Restore x=>Restore (f x)
 |Rejoin l=>Rejoin (f l)
 |Keep t=>Keep (f t)
 |Ordered=>Ordered
 |BankCopies=>BankCopies
 |Marked orig=>Marked (f orig)
 |Propagated orig=>Propagated (f orig)
 |SortReplies=>SortReplies
 |StartGather=>StartGather
 |TagChildren request l r=>TagChildren request (f l) (f r)
 |StoreValue value=>StoreValue (f value)
 |StripKeys=>StripKeys
 |MulCopies rest acc=>MulCopies (f rest) (f acc)
 |MulNext rest shifted=>MulNext (f rest) (f shifted)
 |AddFlag q=>AddFlag q
 |ContinueTest x tail=>ContinueTest x (f tail)
 |Canonical=>Canonical
 |StripZeros=>StripZeros
 |BroadcastBoth l r=>BroadcastBoth (f l) (f r)
 |Fetched default=>Fetched (f default)
 |UnwrapBoth l r=>UnwrapBoth (f l) (f r)
 |EnumerateBoth l r=>EnumerateBoth (f l) (f r)
 |AddCounts=>AddCounts
 end.
Definition registers c:=match c with |Local op=>inports op
 |Sort _|Merge _|Propagate|Gather|Mark|MarkPacket|WriteBank|Strip|StripPacket|HalfWord|Compute _|DropZeros|MapLanes _|SelectFirst|FetchPair|First|Second|ZipBanks|FillBlank|JoinBanks|OpenBank|CountBank|CountWord|SumCounts|FirstBank=>0
 |OpenLeft|Fill|Choose|SplitFilled|MarkKey|MarkData|ReplyMap|ReplyL|ReplyPacket|Access|TagBank _|TailBits _ _|ReverseBits|TestIndex|SelectSecond|Broadcast|FetchArgs|FetchRows|Unwrap|UnwrapCell|UseDefault|EnumerateBank=>1
 |OpenRight|LastFilled|ReplyF|ReplyKey|MemoryReply|RequestReply|UseCarry|CarryValue|EqTail _|Multiply|LowBits _ _|HighBits _ _ _|TestFlag _|ChooseWord=>2
 |PadReply|EqLeft _|EqRight _ _=>3
 end.
Fixpoint roots t:=match t with Done xs=>xs|Job _ root xs=>root::xs|Wait k x=>post_slots k++roots x|Join _ l r=>roots l++roots r|Waiting _ xs r=>xs++roots r end.
Fixpoint nodes t:=match t with Done _|Job _ _ _=>1|Wait _ x|Waiting _ _ x=>S(nodes x)|Join _ l r=>S(nodes l+nodes r)end.
Definition charge t:=nodes t+fold_right Nat.add 0 (map agents(roots t)).
Fixpoint typed t:=match t with Done xs=>length xs<=?2|Job c _ xs=>length xs=?registers c|Wait _ x=>typed x|Join _ l r=>typed l &&typed r|Waiting _ xs r=>(length xs<=?2)&&typed r end.
Fixpoint instantiate env t:=let f:=plug env in match t with Done xs=>Done(map f xs)|Job c x xs=>Job c(f x)(map f xs)|Wait k x=>Wait(post_map f k)(instantiate env x)|Join k l r=>Join k(instantiate env l)(instantiate env r)|Waiting k xs r=>Waiting k(map f xs)(instantiate env r)end.
Definition whole h:=match h with E=>Nil|B=>Blank|Digit bit=>Bit bit(Wire 0)|L=>Leaf(Wire 0)|F=>Fork(Wire 0)(Wire 1)|C=>Cell(Wire 0)(Wire 1)|KL=>LeftFrame(Wire 0)(Wire 1)|KR=>RightFrame(Wire 0)(Wire 1)(Wire 2)|KD=>LastFrame(Wire 0)end.
Definition links off count:=map Wire(seq off count).
Definition job_rule c h:=match c with Local op=>option_map connect(local op h)|_=>invoke c (whole h)(links(arity h)(registers c))end.
Definition conserved xs ys:=forallb(fun i=>count_occ Nat.eq_dec xs i=?count_occ Nat.eq_dec ys i)(xs++ys).
Lemma conservation xs ys:conserved xs ys=true->Permutation xs ys.
Proof. intro H;apply(Permutation_count_occ Nat.eq_dec);intros i;destruct(in_dec Nat.eq_dec i(xs++ys))as [I|I].
 - apply Nat.eqb_eq;exact(proj1(forallb_forall _ _) H i I).
 - assert(L:~In i xs)by(intro L;apply I,in_or_app;auto);assert(R:~In i ys)by(intro R;apply I,in_or_app;auto);rewrite (proj1(count_occ_not_In Nat.eq_dec xs i)L),(proj1(count_occ_not_In Nat.eq_dec ys i)R);reflexivity. Qed.
Definition safe arity t:=(conserved(flat_map wires(roots t))(seq 0 arity) &&(charge t<=?12))&&typed t.
Lemma sound n t:safe n t=true->Permutation(flat_map wires(roots t))(seq 0 n) /\charge t<=12 /\typed t=true.
Proof. unfold safe;rewrite !Bool.andb_true_iff,Nat.leb_le;intros [[P C] T];auto using conservation. Qed.
Definition tested n t:=match t with None=>true|Some rhs=>safe n rhs end.
Definition per_job c h:=tested(arity h+registers c)(job_rule c h).
Definition heads:=[E;B;Digit true;Digit false;L;C;F;KL;KR;KD].
Lemma all_heads h:In h heads. Proof. destruct h;try destruct b;cbn;tauto. Qed.

Definition bools:=concat[
 [true];
 [false]].
Lemma in_bools x:In x bools. Proof. destruct x;vm_compute;repeat first [left;reflexivity|right]. Qed.
Definition ariths:=concat[
 [PRAMProgram.Plus];
 [PRAMProgram.Minus];
 [PRAMProgram.Times];
 [PRAMProgram.Smaller];
 [PRAMProgram.Same];
 [PRAMProgram.Bit]].
Lemma in_ariths x:In x ariths. Proof. destruct x;vm_compute;repeat first [left;reflexivity|right]. Qed.
Definition differences:=concat[
 [Difference];
 [Less];
 [Equal];
 [Decrement]].
Lemma in_differences x:In x differences. Proof. destruct x;vm_compute;repeat first [left;reflexivity|right]. Qed.
Definition local_controls:=concat[
 [Dup];
 [Zip];
 [ZipL];
 [ZipF];
 [Swap];
 [ExchangeF];
 [DescendF];
 [RepCount];
 [Exchange];
 [AtFork];
 [TakeFork];
 [SendCount];
 [Align];
 [AlignL];
 [AlignF];
 flat_map(fun carry=>[(Plus carry)]) bools;
 flat_map(fun carry=>flat_map(fun bit=>[(Await carry bit)]) bools) bools;
 [Increment];
 [AddMap];
 [AddLeaf];
 [AddFork];
 [Erase];
 [ZeroTree];
 [ZeroCount];
 [CompareBanks];
 [OtherLeaf];
 [OtherFork];
 [RecordL];
 [RecordR];
 flat_map(fun gt=>[(CompareL gt)]) bools;
 flat_map(fun gt=>flat_map(fun bit=>[(CompareR gt bit)]) bools) bools;
 flat_map(fun gt=>[(DrainR gt)]) bools;
 flat_map(fun gt=>[(ReverseL gt)]) bools;
 flat_map(fun gt=>[(ReverseR gt)]) bools].
Lemma in_local_controls x:In x local_controls. Proof. destruct x; repeat match goal with z:local_map|-_=>destruct z|z:op|-_=>destruct z|z:difference|-_=>destruct z|z:PRAMProgram.arithmetic|-_=>destruct z|z:bool|-_=>destruct z end;vm_compute;repeat first [left;reflexivity|right]. Qed.
Definition maps:=concat[
 [Normalize];
 [Halve];
 flat_map(fun op=>[(Arithmetic op)]) ariths;
 [SelectValue];
 [BlankZero]].
Lemma in_maps x:In x maps. Proof. destruct x; repeat match goal with z:local_map|-_=>destruct z|z:op|-_=>destruct z|z:difference|-_=>destruct z|z:PRAMProgram.arithmetic|-_=>destruct z|z:bool|-_=>destruct z end;vm_compute;repeat first [left;reflexivity|right]. Qed.
Definition controls:=concat[
 flat_map(fun op=>[(Local op)]) local_controls;
 flat_map(fun ascending=>[(Sort ascending)]) bools;
 flat_map(fun ascending=>[(Merge ascending)]) bools;
 [Propagate];
 [OpenLeft];
 [OpenRight];
 [Fill];
 [Choose];
 [SplitFilled];
 [LastFilled];
 [Gather];
 [Mark];
 [MarkPacket];
 [MarkKey];
 [MarkData];
 [ReplyMap];
 [ReplyL];
 [ReplyF];
 [ReplyPacket];
 [ReplyKey];
 [MemoryReply];
 [RequestReply];
 [PadReply];
 [UseCarry];
 [CarryValue];
 flat_map(fun same=>[(EqLeft same)]) bools;
 flat_map(fun same=>flat_map(fun digit=>[(EqRight same digit)]) bools) bools;
 flat_map(fun same=>[(EqTail same)]) bools;
 [Access];
 flat_map(fun request=>[(TagBank request)]) bools;
 [WriteBank];
 [Strip];
 [StripPacket];
 [Multiply];
 flat_map(fun md=>flat_map(fun q=>[(LowBits md q)]) bools) differences;
 flat_map(fun md=>flat_map(fun q=>flat_map(fun x=>[(HighBits md q x)]) bools) bools) differences;
 flat_map(fun md=>flat_map(fun q=>[(TailBits md q)]) bools) differences;
 [ReverseBits];
 [TestIndex];
 flat_map(fun x=>[(TestFlag x)]) bools;
 [ChooseWord];
 [HalfWord];
 flat_map(fun op=>[(Compute op)]) ariths;
 [DropZeros];
 flat_map(fun m=>[(MapLanes m)]) maps;
 [SelectFirst];
 [SelectSecond];
 [Broadcast];
 [FetchPair];
 [FetchArgs];
 [FetchRows];
 [Unwrap];
 [UnwrapCell];
 [UseDefault];
 [First];
 [Second];
 [ZipBanks];
 [EnumerateBank];
 [FillBlank];
 [JoinBanks];
 [OpenBank];
 [CountBank];
 [CountWord];
 [SumCounts];
 [FirstBank]].
Lemma in_controls x:In x controls. Proof. destruct x; repeat match goal with z:local_map|-_=>destruct z|z:op|-_=>destruct z|z:difference|-_=>destruct z|z:PRAMProgram.arithmetic|-_=>destruct z|z:bool|-_=>destruct z end;vm_compute;repeat first [left;reflexivity|right]. Qed.
Lemma checked_jobs:forallb(fun c=>forallb(per_job c)heads)controls=true.
Proof. vm_compute;reflexivity. Qed.
Theorem job_integrity c h t:job_rule c h=Some t->Permutation(flat_map wires(roots t))(seq 0(arity h+registers c)) /\charge t<=12 /\typed t=true.
Proof. intro E;pose proof(proj1(forallb_forall _ _)checked_jobs c(in_controls c))as C;pose proof(proj1(forallb_forall _ _) C h(all_heads h))as H;unfold per_job in H;rewrite E in H;now apply sound. Qed.
