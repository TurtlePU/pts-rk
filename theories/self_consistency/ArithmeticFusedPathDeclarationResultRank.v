(** In a variable codomain the original application rule either selects
    its operand or copies a variable. These alternatives give the exact
    grade of the physical result for an arbitrary typed normal operand. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticCapturedBinderRows
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationVariableRank ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedSymbolicVariableSource ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicReachedSort ArithmeticSortedLookupMap ArithmeticSubstitutionVariableCases
 ArithmeticSubstitutionFunctionality ArithmeticReadbackFunctionality ArithmeticTermTowerBounds ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters.
Module ArithmeticFusedPathDeclarationResultRank.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead. Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation parts:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar). Local Abbreviation get Q D i X:=(fact(syntax_table Q)(Succ (syntax_bound Q))Lookup[D;i;X]).
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Local Opaque iterate.
Definition agree G Q n k u a b ar h na br h1 nb (mq:derives G(conditions Q))(eq:derives G(Eq a b))(left:derives G(row Q n k u a ar h na))(right:derives G(row Q n k u b br h1 nb)):derives G(Eq na nb).
Proof.
 pose(reverse:=symmetry _ _ _ eq).
 assert(raw:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;a;br]))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ right)];eqs).
 pose(first:=ArithmeticSubstitutionFunctionality.substitution_unique G _ _ k u a ar br(original_model _ _ mq)(and_left _ _ _ left)raw).
 eapply(ArithmeticReadbackFunctionality.readback_unique G true _ _ _ _ n br h h1 na nb);[exact(original_model _ _ mq)|exact(normal_model _ _ mq)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ left)];eqs|exact(and_right _ _ _ right)].
Qed.
Definition copied G Q F T A budget v r p q root s D C j f a U B c cv d dv x hc ha name
 (b:H.basis G Q F T A budget v r p q root s D C)(src:derives G(parts Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))(lit:derives G(Eq(s 5)(var name))):
 derives G(ty(dst F T A)(s 0)D(s 11)(srt d)).
Proof.
 pose(cl:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ src))))))).
 pose(op:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (H.physical b))))))).
 assert(size:derives G(bp Q(iterate 1150 v)))by(apply and_intro;eapply transitive;[exact(and_left _ _ _ (H.small b))|apply increasing|exact(and_right _ _ _ (H.small b))|apply increasing]).
 exact(ArithmeticFusedPathDeclarationVariableRank.on_path G Q F T A budget v r p q root s D C Q(s 5)name d(s 9)(s 10)(s 11)b(and_left _ _ _ (H.ready b))size cl lit op).
Qed.
Definition selected G Q K Z n C D k u a U d x h z raw script w ar ha out A ad ah
 (mq:derives G(conditions Q))(mk:derives G(conditions K))(L:derives G(get Q(ext C U)Zero(srt d)))(one:derives G(read Q(Succ n)a h z))(self:derives G(read Q(Succ n)a x a))
 (main:derives G(row Q n k u z raw script w))(arg:derives G(row Q n k u a ar ha out))(dom:derives G(row K n k u U ad ah A))(arg_ty:derives G(ty Z n D out A)):
 derives G(ty Z n D w(srt d)).
Proof.
 pose(sort0:=ArithmeticSortedLookupMap.zero_value G _ _ C U d(original_model _ _ mq)L).
 pose(target:=ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mk dom sort0).
 pose(e:=ArithmeticReadbackFunctionality.readback_unique G true _ _ _ _ (Succ n)a x h a z(original_model _ _ mq)(normal_model _ _ mq)self one).
 pose(same:=agree _ _ _ _ _ _ _ _ _ _ _ _ _ mq e arg main). pose(sym:=symmetry _ _ _ target).
 eapply ArithmeticFactTransport.transport;[|exact arg_ty];eqs.
Qed.
Theorem variable G Q F T A budget v r p q root s D C j f a U B c cv d dv x hc ha name P ar arg_h out na dr dh
 (b:H.basis G Q F T A budget v r p q root s D C)(mp:derives G(conditions P))
 (src:derives G(parts Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))(body:derives G(Eq B(var name)))
 (arg:derives G(row Q(s 0)(s 2)(s 3)a ar arg_h out))(dom:derives G(row P(s 0)(s 2)(s 3)U dr dh na))(arg_ty:derives G(ty(dst F T A)(s 0)D out na)):
 derives G(ty(dst F T A)(s 0)D(s 11)(srt d)).
Proof.
 pose(mq:=and_left _ _ _ (H.ready b)). pose(orig:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ src))))).
 assert(row0:derives G(row Q(Succ(s 0))Zero a B x hc(s 5)))by(apply and_intro;field src).
 eapply(ArithmeticFusedSymbolicVariableSource.select G Q(Succ(s 0))(ext(s 1)U)Zero a B name(srt d)x hc(s 5)_ mq orig row0 body).
 intros J g mode i bname m data;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 pose(step:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b).
 pose proof(m _ src)as child;rewrite ArithmeticFusedPathDeclarationApplicationSource.fields_ren in child.
 pose proof(data)as info;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in info.
 destruct mode.
 - eapply(copied _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g name)step child);apply symmetry;field info.
 - pose(main:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (H.physical step))))))).
   eapply(selected J(rename_parameters g Q)(rename_parameters g P)(dst(O.rename_parameters g F)(rn g T)(rn g A))(rn g(s 0))(rn g(s 1))(rn g D)(rn g(s 2))(rn g(s 3))(rn g a)(rn g U)(rn g d)(rn g ha)(rn g hc)(rn g(s 5))(rn g(s 9))(rn g(s 10))(rn g(s 11))(rn g ar)(rn g arg_h)(rn g out)(rn g na)(rn g dr)(rn g dh));
   [take m mq conditions_rename|take m mp conditions_rename|field info|field info|field child|exact main|take m arg ArithmeticCapturedBinderRows.row_ren|take m dom ArithmeticCapturedBinderRows.row_ren|take m arg_ty ArithmeticTypedEnvironmentSyntax.typing_rename].
 - eapply(copied _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bname step child);apply symmetry;field info.
Qed.
End ArithmeticFusedPathDeclarationResultRank.
Print Assumptions ArithmeticFusedPathDeclarationResultRank.variable.
