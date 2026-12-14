(** Two consecutive calls on the same signed spine. The outer call
    supplies both prices of the inner result. The inner call supplies
    the counted classifier path for its physically copied right child. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticTypedSourceProductTyping ArithmeticFusedSelectedSpineProduct
 ArithmeticFusedSelectedResultSource ArithmeticFusedSelectedResultProduct ArithmeticProjectedRawInput ArithmeticOccurrenceCopyDescent ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedResultSpine.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation cmp:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation moved:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation offer:=ArithmeticFusedSelectedResultSource.offer.
Theorem consecutive G X n D k u f a x T o parent cb l ar m result
 (M:derives G(ready X))(outer:derives G(orig X(Succ n)D(app f a)x T parent))
 (inner:derives G(orig X(Succ n)D f a(pi(parent 0)(parent 1))o))
 (cut:derives G(Le k n))(su:sc G n u)(tables:derives G(cm cb))(arg:derives G(moved cb k u l a(o 12)ar m))
 (go:derives G(cmp(obs X)(Succ n)D(parent 0)(parent 1)(o 5)(parent 2)(parent 3)(parent 4)(parent 5))->
 offer G n k u(o 1)(parent 0)(parent 1)ar(o 7)result):derives G result.
Proof.
 eapply(ArithmeticFusedSelectedResultSource.application G X n D k u f a(parent 0)(parent 1)o ar result M inner cut su).
 - exists(cb 0),(cb 1);split;[exact(and_left _ _ _ tables)|exact(and_left _ _ _ arg)].
 - apply go;exact(ArithmeticFusedSelectedSpineProduct.component_pair G X(Succ n)D(app f a)x T parent f a o M outer inner).
Qed.
End ArithmeticFusedSelectedResultSpine.
Print Assumptions ArithmeticFusedSelectedResultSpine.consecutive.
