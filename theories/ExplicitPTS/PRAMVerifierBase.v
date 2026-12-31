From Stdlib Require Import Arith.PeanoNat List Bool.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit NetPortSymbols NetCircuitSymbols NetCircuitPortTable PRAMCircuitRules
 PRAMGeneratorMachine PRAMCodeTag PRAMCompileAlphabet PRAMMergeCompiler RAMPortGraph RAMPortInjection RAMPortGenerator RAMPortScalar.
Import ListNotations.
Set Universe Polymorphism.
Definition send s:=match s with PRAMMergeCompiler.datum h=>RAMPortGenerator.common(NetCircuitSymbols.Native(NetPortSymbols.Data h))
 |opcode o=>RAMPortGenerator.common(NetCircuitSymbols.Code o)end.
Definition read s:=match s with RAMPortGenerator.common(NetCircuitSymbols.Native(NetPortSymbols.Data h))=>Some(PRAMMergeCompiler.datum h)
 |RAMPortGenerator.common(NetCircuitSymbols.Code o)=>Some(opcode o)|_=>None end.
Lemma known x:read(send x)=Some x. Proof. now destruct x. Qed.
Lemma identified g s:read g=Some s->g=send s.
Proof. destruct g as [c| | | | | | | | ];try discriminate;destruct c as [n|op| | | | | | | ];try discriminate;try destruct n;
 cbn [read];intro H;try discriminate;inversion H;reflexivity. Qed.
Definition symbol:=PRAMMergeCompiler.symbol RAMPortGenerator.symbol.
Definition gen:RAMPortGenerator.symbol->symbol:=host.
Definition compiler:PRAMCompileAlphabet.symbol->symbol:=PRAMMergeCompiler.compile send.
Definition positive:symbol->bool:=PRAMMergeCompiler.positive RAMPortGenerator.positive.
Definition aux:symbol->nat:=PRAMMergeCompiler.ports RAMPortGenerator.aux.
Definition table roots:=PRAMMergeCompiler.table send read(RAMPortGenerator.table roots).
Definition names roots:=PRAMMergeCompiler.labels send(RAMPortGenerator.names roots).
Lemma shared_p s:RAMPortGenerator.positive(send s)=true. Proof. now destruct s. Qed.
Lemma shared_a s:RAMPortGenerator.aux(send s)=PRAMMergeCompiler.arity s. Proof. now destruct s. Qed.
Lemma gen_polar g:positive(gen g)=RAMPortGenerator.positive g. Proof. reflexivity. Qed.
Lemma gen_arity g:aux(gen g)=RAMPortGenerator.aux g. Proof. reflexivity. Qed.
Lemma compiler_polar k:positive(compiler k)=PRAMCompileAlphabet.positive k. Proof. apply compile_pol,shared_p. Qed.
Lemma compiler_arity k:aux(compiler k)=PRAMCompileAlphabet.aux k. Proof. apply compile_aux,shared_a. Qed.
Lemma gen_rule roots p n:table roots(gen p)(gen n)=option_map(place gen)(RAMPortGenerator.table roots p n). Proof. reflexivity. Qed.
Lemma circuit_off p s:NetCircuitPortTable.table p(match s with PRAMMergeCompiler.datum h=>Native(NetPortSymbols.Data h)|opcode o=>NetCircuitSymbols.Code o end)=None.
Proof. destruct s;destruct(NetCircuitPortTable.table _ _)eqn:E;try reflexivity;
 destruct(NetCircuitPortTable.signature _ _ _ E)as [_ [N _]];discriminate. Qed.
Lemma scalar_off p h:RAMPortScalar.table p(Core(NetPortSymbols.Data h))=None.
Proof. destruct(RAMPortScalar.table _ _)eqn:E;[|reflexivity];destruct(RAMPortScalar.signature _ _ _ E)as [_ [N _]];discriminate. Qed.
Lemma shared_off roots p s:RAMPortGenerator.table roots p(send s)=None.
Proof. destruct p as [c| |g|r| |k|k| | ].
 1:destruct s as [h|o];cbn [send];rewrite RAMPortGenerator.common_rule;[rewrite(circuit_off c(PRAMMergeCompiler.datum h))|rewrite(circuit_off c(opcode o))];reflexivity.
 all:destruct s;cbn [send RAMPortGenerator.table scalar_view];try reflexivity;now rewrite scalar_off.
Qed.
Lemma compiler_rule roots p n:table roots(compiler p)(compiler n)=option_map(place compiler)(PRAMCompileAlphabet.table p n).
Proof. apply compiler_unguarded;auto using known,shared_off. Qed.
Lemma data h:compiler(Tag(PRAMCodeTag.Data h))=gen(RAMPortGenerator.data h). Proof. reflexivity. Qed.
Lemma code o:compiler(Tag(PRAMCodeTag.Code o))=gen(RAMPortGenerator.common(NetCircuitSymbols.Code o)). Proof. reflexivity. Qed.
