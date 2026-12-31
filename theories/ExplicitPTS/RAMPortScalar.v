From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetExchange NetControl NetGates NetNativeRules NetNativeReturns NetPortSymbols NetPortNative RAMPortGraph RAMPortAlgebra RAMPortInjection RAMPortForeign PRAMGeneratorMachine PRAMPortData RAMScalarRules RAMScalarEngine.
Import ListNotations.
Set Universe Polymorphism.
Inductive symbol:=Core(s:NetPortSymbols.symbol)|Value|Action(c:RAMScalarRules.control)|Callback(r:RAMScalarRules.reply).
Definition aux s:=match s with Core n=>NetPortSymbols.aux n|Value=>1|Action c=>S(controls c)|Callback r=>S(reply_ports r)end.
Definition positive s:=match s with Core n=>NetPortNative.positive n|Value=>true|_=>false end.
Definition data h:=Core(NetPortSymbols.Data h).
Definition datum {A:Set}(f:nat->term symbol A):=PRAMPortData.datum data f.
Definition call {A:Set}(f:nat->term symbol A)c x xs (o:term symbol A):=
 equation(datum f x)(node(Action c)(map(datum f)xs++[o])).
Definition continuation {A:Set}(f:nat->term symbol A)r xs(o:term symbol A):=node(Callback r)(map(datum f)xs++[o]).
Definition run_job {A:Set}(f:nat->term symbol A)p x(o:term symbol A):=match p with
 |alu op=>equation(datum f x)(node(Core(NetPortSymbols.Job(Compute op)))[o])
 |copy=>equation(datum f x)(node(Core(NetPortSymbols.Job(Local Dup)))[o])
 |trim=>equation(datum f x)(node(Core(NetPortSymbols.Job ReverseBits))[datum f Nil;node(Core(Post KStripZeros))[o]])end.
Definition result {A:Set}(f:nat->term symbol A)x o:=equation(node Value[datum f x])o.
Definition action {A:Set}(f:nat->term symbol A)g o:=match g with
 |meet c x xs=>call f c x xs o
 |settled answer[x]=>result f x o|settled counting[x;y]=>call f count x[y]o|settled expanding[x;y]=>call f expand x[y]o
 |settled descending[x;y]=>call f down x[y]o|settled ascending[x;y]=>call f up y[x]o
 |settled(send p r)(x::xs)=>run_job f p x(continuation f r xs o)|_=>empty end.
Definition image {A:Set}(f:nat->term symbol A)c o:=match c with
 |machine_cell g=>action f g o|backend r xs t=>open_region Core f t(continuation f r xs o)
 |finished x=>result f x o|stalled=>empty end.
Definition from_reply n:=match n with zero=>Nil|one=>Leaf(Wire 0)|two=>Cell(Wire 0)(Wire 1)end.
Definition table p n:option(graph symbol nat):=match p,n with
 |Core p,Core n=>option_map(place Core)(NetPortNative.table p n)
 |Core(Data h),Action c=>option_map(fun rhs=>action var rhs(var(arity h+controls c)))(RAMScalarRules.rule c h)
 |Core(Reply k),Callback r=>let n:=cells_of k in Some(call var(resume r)(from_reply k)(links n(reply_ports r))(var(n+reply_ports r)))
 |_,_=>None end.
Definition replies:=[ret;add_bit;sub_one;split;double_root;square;compare_root;decide;normalize].
Definition opcodes:=[increment;add;subtract;multiply;half;square_root;bit_depth;two_power;to_unary].
Definition sites:=map RAMScalarRules.start opcodes++[count;expand;down;up;low_first;low_second;flag_bit;flag_end]++map resume replies.
Definition symbols:=map Core NetPortSymbols.names++[Value]++map Action sites++map Callback replies.
Lemma finite s:In s symbols.
Proof. destruct s as [n| |c|r];unfold symbols;repeat rewrite in_app_iff.
 - left;apply in_map,NetPortSymbols.finite.
 - right;left;now left.
 - right;right;left;apply in_map;destruct c;try destruct op;try destruct r;vm_compute;repeat first[left;reflexivity|right].
 - right;right;right;apply in_map;destruct r;vm_compute;repeat first[left;reflexivity|right]. Qed.
Definition checked p n:=match table p n with None=>true|Some g=>positive p&&negb(positive n)&&conserved(free_names g)(seq 0(aux p+aux n))&&NetPortNative.bound_ok g&&graph_arity aux g&&(RAMPortGraph.size g<=?24)end.
Lemma full_table:forallb(fun p=>forallb(checked p)symbols)symbols=true. Proof. vm_compute;reflexivity. Qed.
Theorem signature:rules_well_formed positive aux table 24.
Proof. intros p n g R;pose proof(proj1(forallb_forall _ _)full_table _ (finite p))as C;pose proof(proj1(forallb_forall _ _)C _ (finite n))as G;unfold checked in G;rewrite R,!andb_true_iff,negb_true_iff,Nat.leb_le in G;destruct G as [[[[[P N] F] B] A] H];repeat split;auto using conservation,NetPortNative.internal_ok. Qed.
