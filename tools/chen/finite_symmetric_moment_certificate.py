"""Verify the finite symmetric-moment Hermite certificate in rational arithmetic."""

from decimal import Decimal, localcontext
from fractions import Fraction


NODE_NUMERATORS = (
    0, 43, 170, 381, 670, 1033, 1464, 1956, 2500, 3087,
    3706, 4347, 5000, 5653, 6400, 6913, 7500, 8044, 8536, 8967,
    9330, 9619, 9830, 9957, 10000,
)
SIMPLE_NODES = {0, 6400, 10000}
THRESHOLD = Fraction(6400, 10000)


def step(x):
    return Fraction(int(x >= THRESHOLD))


def hermite_coefficients(nodes):
    """Convert confluent Newton divided differences to ascending powers of z."""
    differences = [step(x) for x in nodes]
    newton = [differences[0]]
    for order in range(1, len(nodes)):
        next_differences = []
        for i in range(len(nodes) - order):
            width = nodes[i + order] - nodes[i]
            if width == 0:
                assert order == 1
                value = Fraction(0)  # Prescribed first derivative at a double node.
            else:
                value = (differences[i + 1] - differences[i]) / width
            next_differences.append(value)
        differences = next_differences
        newton.append(differences[0])

    coefficients = [newton[-1]]
    for i in range(len(newton) - 2, -1, -1):
        updated = [Fraction(0)] * (len(coefficients) + 1)
        for j, coefficient in enumerate(coefficients):
            updated[j] -= nodes[i] * coefficient
            updated[j + 1] += coefficient
        updated[0] += newton[i]
        coefficients = updated
    return coefficients


def value_and_derivative(coefficients, x):
    value = derivative = Fraction(0)
    for coefficient in reversed(coefficients):
        derivative = derivative * x + value
        value = value * x + coefficient
    return value, derivative


def decimal_display(value):
    with localcontext() as context:
        context.prec = 22
        return Decimal(value.numerator) / Decimal(value.denominator)


def main():
    nodes = []
    for numerator in NODE_NUMERATORS:
        multiplicity = 1 if numerator in SIMPLE_NODES else 2
        nodes.extend([Fraction(numerator, 10000)] * multiplicity)
    assert len(nodes) == 47
    coefficients = hermite_coefficients(nodes)
    assert coefficients[0] == 0 and coefficients[-1] != 0
    for numerator in NODE_NUMERATORS:
        x = Fraction(numerator, 10000)
        value, derivative = value_and_derivative(coefficients, x)
        assert value == step(x), (x, value)
        if numerator not in SIMPLE_NODES:
            assert derivative == 0, (x, derivative)

    signed_sum = absolute_sum = Fraction(0)
    normalization = Fraction(1, 2)
    for j, coefficient in enumerate(coefficients[1:], start=1):
        weight = coefficient / normalization
        signed_sum += weight
        absolute_sum += abs(weight)
        normalization *= Fraction(2*j + 1, 2*j)

    margin = Fraction("1.9728") - Fraction(2, 3) * (
        2*signed_sum + Fraction("1e-34") * absolute_sum
    )
    assert Fraction("1.476901") < signed_sum < Fraction("1.476902")
    assert Fraction("2.541e31") < absolute_sum < Fraction("2.542e31")
    assert margin > Fraction("0.0018")
    print("Verified 25 values and 22 derivatives; degree 46.")
    print("S =", decimal_display(signed_sum))
    print("D =", decimal_display(absolute_sum))
    print("margin =", decimal_display(margin))


if __name__ == "__main__":
    main()
