(** Exact interface of a written six-rule conversion. Keep the physical
    child and the equality code in the parent, including the common grade. *)
From ManuscriptArithmeticElaboration Require Export NumericFormation.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation sub:=subst_term.
Local Abbreviation typed H V xs:=(fact H(Succ V) ArithmeticCheckerProgram.Rule xs).
Local Abbreviation row H V op xs:=(fact H(Succ V) op xs).
Definition code A B p eqp:=TypingProgram.node CConversion [A;B;p;eqp].
Definition entries V H n D E p t A B g eqp x y:=
 And(typed H V [n;D;E;p;t;A;g])
 (And(row H V Code[n;A;x])(And(row H V Code[n;B;y])(row H V Tree[n;eqp;x;y]))).
Definition input V H n D E p t A B g eqp:=ArithmeticBoundedQuantifierBlocks.exists_block 2 V
 (entries(up 2 V)(up 2 H)(up 2 n)(up 2 D)(up 2 E)(up 2 p)(up 2 t)(up 2 A)(up 2 B)(up 2 g)(up 2 eqp)(Var 1)(Var 0)).
Lemma entries_sub V H n D E p t A B g eqp x y s:subst_formula s(entries V H n D E p t A B g eqp x y)=
 entries(sub s V)(sub s H)(sub s n)(sub s D)(sub s E)(sub s p)(sub s t)(sub s A)(sub s B)(sub s g)(sub s eqp)(sub s x)(sub s y).
Proof. unfold entries;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma input_ren V H n D E p t A B g eqp f:rename_formula f(input V H n D E p t A B g eqp)=
 input(rn f V)(rn f H)(rn f n)(rn f D)(rn f E)(rn f p)(rn f t)(rn f A)(rn f B)(rn f g)(rn f eqp).
Proof. unfold input;rewrite ArithmeticBoundedClauseSyntax.block_rename,<-ArithmeticDomainSyntax.variables_substitution,entries_sub,!ArithmeticSubstitutionComposition.term_variables,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma emit G V H n D E p t A B g eqp x y (r:derives G(entries V H n D E p t A B g eqp x y)):
 derives G(input V H n D E p t A B g eqp).
Proof. pose (z:=fun i=>nth i [y;x] Zero).
 eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ z).
 - pose (proof:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r))).
   intros [|[|i]] ok;try lia;apply ArithmeticDiscreteOrder.reflects;first[exact(field_bound _ _ _ _ _ 3 proof)|exact(field_bound _ _ _ _ _ 2 proof)].
 - rewrite entries_sub,!ArithmeticLocalAssignments.assign_up;exact r.
Qed.
Local Ltac code_field F i:=let q:=fresh "field" in pose proof(F i)as q;cbn [head_row typing nth snd] in q;exact q.
Theorem necessary G V R m H n D E p t A B g eqp (M:derives G(TypingProgram.model V R m H))
 (parent:derives G(typed H V [n;D;E;code A B p eqp;t;B;g])):derives G(input V H n D E p t A B g eqp).
Proof.
 eapply(TypingViews.inspect _ _ _ _ _ TypingViews.types _ _ _ TypingViews.type_group TypingViews.type_family M parent).
 intros k eligible;destruct k;cbn in eligible;try solve[exfalso;intuition discriminate].
 all:intros J f a act F C O;rewrite input_ren.
 1-5:apply false_elim;pose (different:=F 3);
 first[eapply(ArithmeticTreeDeductions.unary_distinct _ CSort CConversion);[discriminate|exact different]|
       eapply(ArithmeticTreeDeductions.unary_distinct _ CVar CConversion);[discriminate|exact different]|
       eapply(ArithmeticTreeDeductions.unary_distinct _ CProduct CConversion);[discriminate|exact different]|
       eapply(ArithmeticTreeDeductions.unary_distinct _ CAbstraction CConversion);[discriminate|exact different]|
       eapply(ArithmeticTreeDeductions.unary_distinct _ CApplication CConversion);[discriminate|exact different]].
 assert (fields:derives J(Eq(codes[a 3;a 4;a 5;a 6])(codes[rn f A;rn f B;rn f p;rn f eqp])))
   by (apply(ArithmeticTreeDeductions.unary_injective _ CConversion);exact(F 3)).
 pose (more:=ArithmeticPairDeductions.second _ _ _ _ _ fields).
 pose (end0:=ArithmeticPairDeductions.second _ _ _ _ _ more).
 pose (e0:=ArithmeticPairDeductions.first _ _ _ _ _ fields).
 pose (e1:=ArithmeticPairDeductions.first _ _ _ _ _ more).
 pose (e2:=ArithmeticPairDeductions.first _ _ _ _ _ end0).
 pose (e3:=ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ end0)).
 apply (emit _ _ _ _ _ _ _ _ _ _ _ _ (a 9)(a 10)).
 apply and_intro.
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [a 0;a 1;a 2;a 5;a 7;a 3;a 8]);[|exact(C 0 _ _ eq_refl)].
   repeat split;first[exact(F 0)|exact(F 1)|exact(F 2)|exact e2|exact(F 4)|exact e0|exact(F 6)|exact tt].
 - apply and_intro;[|apply and_intro].
   + eapply ArithmeticCallArguments.three_equal;[exact(F 0)|exact e0|apply eq_reflexivity|exact(C 1 _ _ eq_refl)].
   + eapply ArithmeticCallArguments.three_equal;[exact(F 0)|exact e1|apply eq_reflexivity|exact(C 2 _ _ eq_refl)].
   + eapply ArithmeticCallArguments.four_equal;[exact(F 0)|exact e3|apply eq_reflexivity|apply eq_reflexivity|exact(C 3 _ _ eq_refl)].
Qed.
Print Assumptions necessary.
Definition parent_fields n D E p t A B g eqp:=[n;D;E;code A B p eqp;t;B;g].
Lemma from_entries G V R m H n D E p t A B g eqp x y (M:derives G(TypingProgram.model V R m H))
 (r:derives G(entries V H n D E p t A B g eqp x y))
 (fit:derives G(Le(invoke ArithmeticCheckerProgram.Rule(parent_fields n D E p t A B g eqp))V)):
 derives G(typed H V (parent_fields n D E p t A B g eqp)).
Proof.
 pose(a:=NumericFormation.registers [n;D;E;A;B;p;eqp;t;g;x;y]).
 pose (prev:=and_left _ _ _ r). pose (left:=and_left _ _ _ (and_right _ _ _ r)).
 pose (right:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ r))).
 pose (equation:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r))).
 eapply (TypingRows.install _ _ _ _ _ TypingProgram.conversion a);[exact M| | |apply eq_reflexivity|apply eq_reflexivity|exact fit].
 - intros idx small;unfold a,NumericFormation.registers;destruct idx as [|[|[|[|[|[|[|[|[|[|[|idx]]]]]]]]]]];try (cbn [TypingRows.arity] in small;lia).
   all:apply ArithmeticDiscreteOrder.reflects;first[exact(field_bound _ _ _ _ _ 0 prev)|exact(field_bound _ _ _ _ _ 1 prev)|
      exact(field_bound _ _ _ _ _ 2 prev)|exact(field_bound _ _ _ _ _ 3 prev)|exact(field_bound _ _ _ _ _ 4 prev)|
      exact(field_bound _ _ _ _ _ 5 prev)|exact(field_bound _ _ _ _ _ 6 prev)|exact(field_bound _ _ _ _ _ 1 right)|
      exact(field_bound _ _ _ _ _ 1 equation)|exact(field_bound _ _ _ _ _ 2 equation)|exact(field_bound _ _ _ _ _ 3 equation)].
 - apply and_intro;[exact prev|apply and_intro;[exact left|apply and_intro;[exact right|apply and_intro;[exact equation|apply eq_reflexivity]]]].
Qed.
Theorem sufficient G V R m H n D E p t A B g eqp (M:derives G(TypingProgram.model V R m H))
 (premises:derives G(input V H n D E p t A B g eqp))
 (fit:derives G(Le(invoke ArithmeticCheckerProgram.Rule(parent_fields n D E p t A B g eqp))V)):
 derives G(typed H V (parent_fields n D E p t A B g eqp)).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact premises]. unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?X::?J) _=>pose(mv:=under_block 2 G V X);pose(r:=here J X) end.
 rewrite fact_rename;pose proof(mv _ M)as md;rewrite TypingViews.model_ren in md.
 pose proof(mv _ fit)as f;cbn [rename_formula] in f;rewrite ArithmeticCallSyntax.invoke_rename in f.
 eapply from_entries;[exact md|exact r|exact f].
Qed.
Theorem exact_conversion G V R m H n D E p t A B g eqp (M:derives G(TypingProgram.model V R m H)):
 let xs:=parent_fields n D E p t A B g eqp in
 let parent:=typed H V xs in
 let required:=And(Le(invoke ArithmeticCheckerProgram.Rule xs)V)(input V H n D E p t A B g eqp) in
 derives G(And(Imp parent required)(Imp required parent)).
Proof. intros xs parent required. apply and_intro;apply imp_intro.
 - apply and_intro;[apply ArithmeticDiscreteOrder.reflects;exact(and_left _ _ _ (here G parent))|].
   eapply necessary;[apply under;exact M|apply here].
 - eapply sufficient;[apply under;exact M|exact(and_right _ _ _ (here G required))|exact(and_left _ _ _ (here G required))].
Qed.
Print Assumptions exact_conversion.
