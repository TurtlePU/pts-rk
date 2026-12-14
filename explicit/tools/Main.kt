package ptsrk.explicit

import kotlin.system.exitProcess

fun main(args: Array<String>) {
    when {
        args.firstOrNull() == "check" -> Checker.checkStdIn()
        args.contentEquals(arrayOf("elaborate")) -> Typechecker.elaborateStdIn()
        else -> {
            System.err.println("Expected check or elaborate")
            exitProcess(2)
        }
    }
}
