(** One closed numerical test, independent of the cut flag, arithmetic
    sentence, and source derivation. Its payload is one margin followed by
    23 original Hilbert words, encoded in binary. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Hw Require Import Theories ProofCode BinaryCodec HSetSemantics.
From Pi1Limits Require Import RelativeSumLocal.
From Pi1Limits Require ZeroMarginLaws ZeroMarginChecked GraphCertificate CalibratedForward
 SumArithmeticSeed RelativeSumForward RelativeSumWords DirectNumbers.
Import ListNotations.
Unset Implicit Arguments.

Inductive slot := scalar | pair_law (op:operation) | local_law (s:ZeroMarginChecked.slot).
Definition operations := [equal;is_zero;order;next;power;plus;times].
Definition recurrences := [ZeroMarginLaws.add0;ZeroMarginLaws.addS;
 ZeroMarginLaws.mul0;ZeroMarginLaws.mulS;ZeroMarginLaws.exp0;ZeroMarginLaws.expS].
Definition local_slots := map ZeroMarginChecked.arithmetic recurrences ++
 map ZeroMarginChecked.atomic operations ++ [ZeroMarginChecked.subpairs;ZeroMarginChecked.covering].
Definition slots := scalar :: map pair_law operations ++ map local_law local_slots.
Lemma complete (s:slot):In s slots.
Proof.
 destruct s as[|o|[c|o| |]];try destruct o;try destruct c;cbn;tauto.
Qed.
Example length_of_basis : length slots=23%nat.
Proof. reflexivity. Qed.

Definition check margin s := match s with
 | scalar=>check_code_for TH(GraphCertificate.sentence margin)
 | pair_law op=>check_code_for TEA(SumArithmeticSeed.formula_at op)
 | local_law s=>check_code_for TH(ZeroMarginChecked.sentence s)
 end.
Definition word_bits w := match w with N0=>[false]|Npos p=>true::pos_bits p end.
Definition parse_word bits := match bits with
 | []=>None|false::rest=>Some(N0,rest)
 | true::rest=>match parse_pos rest with Some(p,suffix)=>Some(Npos p,suffix)|_=>None end
 end.
Lemma word_roundtrip w suffix:parse_word(word_bits w++suffix)=Some(w,suffix).
Proof. destruct w;cbn;now rewrite ?pos_parse_encode. Qed.
Fixpoint check_words margin ss bits := match ss with
 | []=>match bits with []=>true|_=>false end
 | s::rest=>match parse_word bits with
    | Some(w,suffix)=>check margin s w && check_words margin rest suffix
    | None=>false end
 end.
Lemma extracted margin ss bits:check_words margin ss bits=true ->
 forall s,In s ss -> exists w,check margin s w=true.
Proof.
 revert bits;induction ss as[|a rest ih];intros bits ok s inside;[contradiction|].
 cbn [check_words]in ok;destruct(parse_word bits)as[[w suffix]|];[|discriminate].
 apply andb_true_iff in ok as[one others]. destruct inside as[<-|later];[now exists w|exact(ih suffix others s later)].
Qed.
Lemma packed margin ss:(forall s,In s ss->exists w,check margin s w=true)->
 exists bits,check_words margin ss bits=true.
Proof.
 induction ss as[|s rest ih];intro words;[now exists []|].
 destruct(words s(or_introl eq_refl))as[w one].
 destruct(ih(fun a inside=>words a(or_intror inside)))as[bits others].
 exists(word_bits w++bits);cbn[check_words];now rewrite word_roundtrip,one,others.
Qed.

Definition accepts (code:positive):bool :=
 match parse_nat(code_bits code)with
 | Some(m,bits)=>check_words m slots bits | None=>false end.
Definition install code (ok:accepts code=true):RelativeSumWords.inputs.
Proof.
 unfold accepts in ok;destruct(parse_nat(code_bits code))as[[m bits]|];[|discriminate].
 pose(all:=fun s=>extracted m slots bits ok s (complete s)).
 constructor;[exists m;exact(all scalar)|intro o;exact(all(pair_law o))|intro s;exact(all(local_law s))].
Qed.
Theorem exact_basis :(exists code,accepts code=true)<->RelativeSumWords.inputs.
Proof.
 split;[intros[code ok];exact(install code ok)|intros[[m [w scalar_ok]] ea h]].
 assert(all:forall s,In s slots->exists v,check m s v=true).
 { intros[|o|s] _;[now exists w|exact(ea o)|exact(h s)]. }
 destruct(packed m slots all)as[bits ok].
 exists(bits_code(nat_bits m++bits));unfold accepts.
 now rewrite code_bits_bits_code,nat_parse_encode.
Qed.
Definition compile code (ok:accepts code=true) (two:bool):DirectNumbers.produces two :=
 match two as b return DirectNumbers.produces b with
 | true=>RelativeSumForward.calibrated(install code ok)
 | false=>CalibratedForward.single(RelativeSumWords.scalar(install code ok)) end.
Theorem existence (classic:h_classical):exists code,accepts code=true.
Proof. exact(proj2 exact_basis(RelativeSumWords.inputs_exist classic)). Qed.
Print Assumptions exact_basis.
Print Assumptions compile.
Print Assumptions existence.
