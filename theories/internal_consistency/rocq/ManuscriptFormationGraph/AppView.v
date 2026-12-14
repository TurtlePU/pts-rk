(** Recover rule 6's computed substitution and child judgments from its
    physical key and original Tree row. The key distinguishes conversion. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require Application.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerInversion ArithmeticCheckerRules ArithmeticClauseArguments
 ArithmeticHornCases ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticCallArguments
 ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticCallCongruence
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticFactTransport ArithmeticDomainSyntax ArithmeticDiscreteOrder ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHornProofs.ArithmeticHornProofs.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation ap:=(binary TApp).
Local Abbreviation appj d D f u y:=(tj d D(ap f u)y).
Definition key d D A B f u:=pair_term(nc 6)(codes[d;D;A;B;f;u]).
Lemma key_ren d D A B f u l:rn l(key d D A B f u)=key(rn l d)(rn l D)(rn l A)(rn l B)(rn l f)(rn l u).
Proof. unfold key;rewrite ArithmeticCallSyntax.pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename;reflexivity. Qed.
Lemma literal_disjoint G x y (bad:x<>y)(row:derives G(Eq(literal x)(literal y))):derives G Bot.
Proof.
 revert y bad row;induction x as [t|a ih b jh];intros [s|c d] bad row.
 - eapply imp_elim;[apply ArithmeticCallBounds.numeral_distinct;intro e;apply bad;f_equal;apply tag_injective,e|exact row].
 - eapply ArithmeticTreeDeductions.pair_small;[apply tag_bound|exact(ArithmeticEquality.symmetry _ _ _ row)].
 - eapply ArithmeticTreeDeductions.pair_small;[apply tag_bound|exact row].
 - assert(dec:forall x y:code,{x=y}+{x<>y})by(intros;decide equality;decide equality).
   destruct(dec a c)as [->|ne];[eapply jh;[intro e;apply bad;now rewrite e|eapply ArithmeticPairDeductions.second;exact row]|
    eapply ih;[exact ne|eapply ArithmeticPairDeductions.first;exact row]].
Qed.
Lemma no_rule G W R cl i v j0 js0 d D A B f u j js Z
 (head0:head cl=invoke Rule[pair_term(nc i)v;j0;js0])(no:encode_nat i<>encode_nat 6):
 ArithmeticHornCases.branch cl G W R(Succ W)(invoke Rule[key d D A B f u;j;js]) Z.
Proof.
 unfold ArithmeticHornCases.branch;apply false_elim.
 match goal with |-derives (?T::?K) _=>pose(proj:=here K T)end.
 pose proof(ArithmeticClauseArguments.argument _ cl R(Succ W)Rule _ [key d D A B f u;j;js] 0 head0 proj)as E.
 cbn[nth]in E;unfold ArithmeticClauseFormula.up in E;rewrite key_ren in E.
 apply(literal_disjoint _ _ _ no (ArithmeticPairDeductions.first _ _ _ _ _ E)).
Qed.
Definition aligned W R d D A B f u y js:=And(Eq(codes(Application.goals d D A B f u))js)
 (rr W R Substitute[Zero;u;B;y]).
Lemma ren W R d D A B f u y js l:rename_formula l(aligned W R d D A B f u y js)=
 aligned(rn l W)(rn l R)(rn l d)(rn l D)(rn l A)(rn l B)(rn l f)(rn l u)(rn l y)(rn l js).
Proof. unfold aligned,Application.goals;cbn[rename_formula];rewrite ArithmeticTypedSourceApplicationRules.codes_rename,fact_rename;
 cbn[map];rewrite !ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Ltac pairs E l:=let x:=fresh "field" in let t:=fresh "tail" in
 pose proof(ArithmeticPairDeductions.first _ _ _ _ _ E)as x;pose proof(ArithmeticPairDeductions.second _ _ _ _ _ E)as t;clear E;rename t into E;rename x into l.
Lemma rule G W R d D A B f u y js (raw:derives G(model W R(Succ W)))
 (row:derives G(rr W R Rule[key d D A B f u;appj d D f u y;js])):
 derives G(aligned W R d D A B f u y js).
Proof.
 eapply ArithmeticHornCases.checker;[|exact raw|exact(and_left _ _ _ row)|exact(and_right _ _ _ row)].
 cbn[ArithmeticCheckerInversion.selected ArithmeticCheckerRules.rules ArithmeticHornCases.branches].
 repeat lazymatch goal with |-(_ * _)%type=>split end;try exact tt.
 all:try solve[lazymatch goal with |-ArithmeticHornCases.branch ?cl _ _ _ _ _ _=>
  let t:=eval cbv beta iota zeta delta [head cl make] in (head cl) in
  lazymatch t with invoke Rule[pair_term(nc ?i)?v;?j;?ls]=>
   exact(no_rule G W R cl i v j ls d D A B f u _ _ _ eq_refl ltac:(discriminate)) end end].
 unfold ArithmeticHornCases.branch;change (ArithmeticClauseFormula.local_count ArithmeticCheckerRules.rule_application) with 9;
 unfold ArithmeticQuantifierBlocks.raise;rewrite ren.
 match goal with |-derives (?T::?K) _=>pose(proj:=here K T)end.
 let h:=eval cbv [head ArithmeticCheckerRules.rule_application make] in(head ArithmeticCheckerRules.rule_application) in
 lazymatch h with invoke Rule ?args=>
 pose proof(ArithmeticClauseArguments.argument _ ArithmeticCheckerRules.rule_application R(Succ W)Rule args [key d D A B f u;appj d D f u y;js] 0 eq_refl proj)as regs;
 pose proof(ArithmeticClauseArguments.argument _ ArithmeticCheckerRules.rule_application R(Succ W)Rule args [key d D A B f u;appj d D f u y;js] 1 eq_refl proj)as label;
 pose proof(ArithmeticClauseArguments.argument _ ArithmeticCheckerRules.rule_application R(Succ W)Rule args [key d D A B f u;appj d D f u y;js] 2 eq_refl proj)as goals end.
 pose proof(ArithmeticClauseArguments.premise _ ArithmeticCheckerRules.rule_application R(Succ W)
 (invoke Rule[key d D A B f u;appj d D f u y;js]) 6 Substitute [Zero;Var 7;Var 5;Var 8] ltac:(cbn;lia)eq_refl proj)as cut.
 cbn[nth]in regs,label,goals;change(ArithmeticClauseFormula.local_count ArithmeticCheckerRules.rule_application)with 9 in regs,label,goals,cut;
 unfold ArithmeticClauseFormula.up in regs,label;rewrite key_ren in regs;rewrite ArithmeticTypedSourceTreeViews.tj_rename in label.
 pose(tail:=ArithmeticPairDeductions.second _ _ _ _ _ regs).
 pairs tail d0. pairs tail ctx. pairs tail dom. pairs tail fam. pairs tail fn. pairs tail arg.
 pose(out:=snd(snd(snd(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ label)))).
 unfold aligned;apply and_intro.
 - eapply ArithmeticEquality.transitivity;[|exact goals];unfold Application.goals;cbn[codes];apply ArithmeticCallCongruence.pair_equal.
   + apply ArithmeticTypedSourceApplicationRules.tj_equal;try (apply ArithmeticEquality.symmetry;assumption).
     apply ArithmeticBinaryConstructors.binary_equal;apply ArithmeticEquality.symmetry;assumption.
   + apply ArithmeticCallCongruence.pair_equal;[apply ArithmeticTypedSourceApplicationRules.tj_equal;apply ArithmeticEquality.symmetry;assumption|apply eq_reflexivity].
 - eapply ArithmeticFactTransport.transport;[|exact cut];repeat split;first[exact tt|apply eq_reflexivity|exact arg|exact fam|exact out].
Qed.
Definition fields W R d D A B f u y cs:=And(rr W R Children[cs;codes(Application.goals d D A B f u)])
 (rr W R Substitute[Zero;u;B;y]).
Lemma fields_ren W R d D A B f u y cs l:rename_formula l(fields W R d D A B f u y cs)=
 fields(rn l W)(rn l R)(rn l d)(rn l D)(rn l A)(rn l B)(rn l f)(rn l u)(rn l y)(rn l cs).
Proof. unfold fields,Application.goals;cbn[rename_formula];rewrite !fact_rename;cbn[map];rewrite ArithmeticTypedSourceApplicationRules.codes_rename;cbn[map];
 rewrite !ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Theorem from_tree G W R d D A B f u y cs (raw:derives G(model W R(Succ W)))
 (src:derives G(rr W R Tree[pair_term(appj d D f u y)(pair_term(key d D A B f u)cs);appj d D f u y])):
 derives G(fields W R d D A B f u y cs).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticTypedSourceTreeViews.unpack_node _ _ _ _ _ raw src)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite fields_ren.
 match goal with |-derives (?T::?K) _=>pose(proj:=here K T);pose proof(ArithmeticSourceModelWitnesses.under_block 3 G W T _ raw)as m end;rewrite model_rename in m.
 pose proof(and_left _ _ _ proj)as e;unfold ArithmeticClauseFormula.up in e;rewrite !ArithmeticCallSyntax.pair_rename,key_ren in e.
 pose(tail:=ArithmeticPairDeductions.second _ _ _ _ _ e).
 pose(r:=ArithmeticPairDeductions.first _ _ _ _ _ tail). pose(c:=ArithmeticPairDeductions.second _ _ _ _ _ tail).
 pose proof(and_left _ _ _(and_right _ _ _ proj))as tr;unfold ArithmeticClauseFormula.up in tr;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename in tr.
 pose(rr0:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ r(eq_reflexivity _ _)(eq_reflexivity _ _)tr).
 pose(a:=rule _ _ _ _ _ _ _ _ _ _ _ m rr0).
 apply and_intro;[|exact(and_right _ _ _ a)].
 eapply two_equal;[exact c|apply ArithmeticEquality.symmetry;exact(and_left _ _ _ a)|exact(and_right _ _ _(and_right _ _ _ proj))].
Qed.
Print Assumptions from_tree.
