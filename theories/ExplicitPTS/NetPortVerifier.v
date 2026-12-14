From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetPortSymbols NetCircuitSymbols NetCircuitPortTable NetHostTemplates NetFrontPorts NetDispatchCompiled NetDispatchSites PRAMCircuitRules PRAMGeneratorMachine PRAMGeneratorRules PRAMCodeTag PRAMCompileAlphabet PRAMMergeCompiler PRAMVerifierBase PRAMPortSignature RAMPortGenerator RAMPortGraph RAMPortInjection RAMPortFusion.
Import ListNotations NetHostTemplates.
Set Universe Polymorphism.
Inductive symbol:=Base(s:PRAMVerifierBase.symbol)|Host(s:site)|Word(w:NetWords.control)|Bits(b:NetBits.state)|Failure.
Definition generator s:=Base(PRAMVerifierBase.gen s).
Definition compiler s:=Base(PRAMVerifierBase.compiler s).
Definition circuit s:=generator(RAMPortGenerator.common s).
Definition native s:=circuit(NetCircuitSymbols.Native s).
Definition data h:=native(NetPortSymbols.Data h).
Definition peeks p:=match p with both _ _|PRAMGeneratorMachine.append|choice _ _|iterate _=>true|_=>false end.
Definition entry(p q:script)b:=if b:bool then q else p.
Definition flags p q:=(peeks p,peeks q).
Definition label_at p q l:=match l with
 |host s=>Host s|NetHostTemplates.pair=>data C|nil=>data E|value=>circuit NetCircuitSymbols.Value|failure=>Failure|copy=>circuit(NetCircuitSymbols.Code PRAMCircuitRules.copy)|count=>circuit(NetCircuitSymbols.Code PRAMCircuitRules.count)
 |apply_code=>circuit Apply|reverse=>native(NetPortSymbols.Job ReverseBits)|trim=>native(Post(NetPortSymbols.label StripZeros))|trimmed=>native(Reply NetPortSymbols.one)
 |generated=>generator RAMPortGenerator.returned|generate b=>generator(desk(beginning(entry p q b)))
 |pulse=>compiler PRAMCompileAlphabet.Pulse|compile=>compiler(Desk NetDispatchCompiled.command(NetDispatchSites.launch another))|translate=>compiler(Tag PRAMCodeTag.Start)|tagged=>compiler(Tag PRAMCodeTag.Tagged)end.
Definition positive s:=match s with Base b=>PRAMVerifierBase.positive b|Failure=>true|_=>false end.
Definition arity s:=match s with Base b=>PRAMVerifierBase.aux b|Word k=>S(NetWords.aux k)|Bits b=>S(argc b)|Host k=>NetHostTemplates.arity(false,false)(host k)|Failure=>0 end.
Definition head_at s:=match s with Base(PRAMMergeCompiler.host(RAMPortGenerator.common(NetCircuitSymbols.Native(NetPortSymbols.Data h))))=>Some h|_=>None end.
Definition signal s:=match s with Base(PRAMMergeCompiler.host(RAMPortGenerator.common(NetCircuitSymbols.Native(NetPortSymbols.Data C))))=>Some pair
 |Base(PRAMMergeCompiler.host(RAMPortGenerator.common(NetCircuitSymbols.Native(NetPortSymbols.Data E))))=>Some NetHostTemplates.nil
 |Base(PRAMMergeCompiler.host(RAMPortGenerator.common(NetCircuitSymbols.Native(NetPortSymbols.Reply NetPortSymbols.one))))=>Some trimmed
 |Base(PRAMMergeCompiler.host(RAMPortGenerator.common NetCircuitSymbols.Value))=>Some value|Base(PRAMMergeCompiler.host RAMPortGenerator.returned)=>Some generated
 |Base(private(Tag PRAMCodeTag.Tagged))=>Some tagged|Failure=>Some failure|_=>None end.
Definition table p q c x n:option(graph symbol nat):=match n with
 |Base b=>match x with Base a=>option_map(place Base)(PRAMVerifierBase.table[p;q]a b)|_=>None end
 |Word w=>match head_at x with Some h=>NetFrontPorts.wrow data Word(circuit NetCircuitSymbols.Value)h w|_=>None end
 |Bits b=>match head_at x with Some h=>NetFrontPorts.brow data Word Bits(circuit NetCircuitSymbols.Value)Failure c h b|_=>None end
 |Host s=>match signal x with Some k=>option_map(place(label_at p q))(row(flags p q)k s)|_=>None end|Failure=>None end.
Lemma polarity p q l:positive(label_at p q l)=yes l. Proof. destruct l;reflexivity. Qed.
Lemma ports p q l:arity(label_at p q l)=NetHostTemplates.arity(flags p q)l.
Proof. destruct l;try reflexivity;destruct second;[destruct q|destruct p];reflexivity. Qed.
Lemma inherited p q c i j:table p q c(Base i)(Base j)=option_map(place Base)(PRAMVerifierBase.table[p;q]i j). Proof. reflexivity. Qed.
Lemma generator_table p q c i j:table p q c(generator i)(generator j)=option_map(place generator)(RAMPortGenerator.table[p;q] i j).
Proof. unfold generator;rewrite inherited,PRAMVerifierBase.gen_rule;destruct(RAMPortGenerator.table[p;q] i j);cbn;[f_equal;rewrite place_twice;reflexivity|reflexivity]. Qed.
Lemma compiler_table p q c i j:table p q c(compiler i)(compiler j)=option_map(place compiler)(PRAMCompileAlphabet.table i j).
Proof. unfold compiler;rewrite inherited,PRAMVerifierBase.compiler_rule;destruct(PRAMCompileAlphabet.table i j);cbn;[f_equal;rewrite place_twice;reflexivity|reflexivity]. Qed.
Lemma circuit_table p q c i j:table p q c(circuit i)(circuit j)=option_map(place circuit)(NetCircuitPortTable.table i j).
Proof. unfold circuit;rewrite generator_table,RAMPortGenerator.common_rule;destruct(NetCircuitPortTable.table i j);cbn;[f_equal;rewrite place_twice;reflexivity|reflexivity]. Qed.
Lemma native_table p q c i j:table p q c(native i)(native j)=option_map(place native)(NetPortNative.table i j).
Proof. unfold native;rewrite circuit_table,NetCircuitPortTable.internal;destruct(NetPortNative.table i j);cbn;[f_equal;rewrite place_twice;reflexivity|reflexivity]. Qed.
Lemma known_data x h:head_at x=Some h->x=data h.
Proof. destruct x as [[g|t]| | | | ];try discriminate;destruct g as [s| | | | | | | | ];try discriminate;destruct s as [v| | | | | | | | ];try discriminate;destruct v;intro H;inversion H;reflexivity. Qed.
Lemma known_signal p q x s:signal x=Some s->x=label_at p q s.
Proof. destruct x as [[g|t]| | | | ];try discriminate;try solve[intro K;inversion K;reflexivity].
 - destruct g as [s'| | | | | | | | ];try discriminate;try solve[intro K;inversion K;reflexivity];destruct s' as [v| | | | | | | | ];try discriminate;try solve[intro K;inversion K;reflexivity];destruct v;try discriminate;[destruct h|destruct n];try discriminate;intro K;inversion K;reflexivity.
 - destruct t as [t| | ];try discriminate;destruct t;try discriminate;intro K;inversion K;reflexivity. Qed.
Lemma checked p q c K:rules_well_formed PRAMVerifierBase.positive PRAMVerifierBase.aux(PRAMVerifierBase.table[p;q])K->rules_well_formed positive arity(table p q c)(K+12+9+c).
Proof. intros BaseOK x n g R;destruct n as [n|s|k|k|];[destruct x as [x| | | | ];try discriminate;rewrite inherited in R;destruct(PRAMVerifierBase.table[p;q]x n)as [z|]eqn:T;try discriminate;inversion R;subst;pose proof(embedded Base PRAMVerifierBase.positive positive PRAMVerifierBase.aux arity (PRAMVerifierBase.table[p;q])K x n z(fun _=>eq_refl)(fun _=>eq_refl)BaseOK T)as A| | | |discriminate].
 - destruct A as [P[N[W[B[A Z]]]]];split;[exact P|split;[exact N|split;[exact W|split;[exact B|split;[exact A|lia]]]]].
 - cbn [table]in R;destruct(signal x)as [l|]eqn:L;try discriminate;destruct(row(flags p q)l s)as [z|]eqn:T;try discriminate;inversion R;subst;rewrite(known_signal p q _ _ L);pose proof(embedded(label_at p q)_ _ _ _ _ _ l(host s)z(polarity _ _)(ports _ _)(NetHostTemplates.signature(flags p q))T)as [P[N[W[B[A Z]]]]];split;[exact P|split;[exact N|split;[exact W|split;[exact B|split;[exact A|lia]]]]].
 - cbn [table]in R;destruct(head_at x)as [h|]eqn:L;try discriminate;rewrite(known_data _ _ L);pose proof(NetFrontPorts.valid_word data Word(circuit NetCircuitSymbols.Value)Failure arity(fun _=>eq_refl)(fun _=>ltac:(cbn;lia))eq_refl eq_refl _ _ _ R)as [W[B[A Z]]];split;[reflexivity|split;[reflexivity|split;[exact W|split;[exact B|split;[exact A|lia]]]]].
 - cbn [table]in R;destruct(head_at x)as [h|]eqn:L;try discriminate;rewrite(known_data _ _ L);pose proof(NetFrontPorts.valid_bit data Word Bits(circuit NetCircuitSymbols.Value)Failure arity(fun _=>eq_refl)(fun _=>ltac:(cbn;lia))(fun _=>ltac:(cbn;lia))eq_refl eq_refl _ _ _ _ R)as [W[B[A Z]]];split;[reflexivity|split;[reflexivity|split;[exact W|split;[exact B|split;[exact A|lia]]]]]. Qed.
